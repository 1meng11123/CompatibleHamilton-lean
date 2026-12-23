import Sharp.Blocks
open Finset
open scoped Classical
namespace Sharp.Blocks
variable {m h : ℕ}

def arc (h : ℕ) (x y : Fin m) := ∃ i : Fin h, (x.val+(i.val+1))%m = y.val

lemma back (hh : 2*h < m) (x y : Fin m) (i : Fin h) :
    (y.val+(i.val+1))%m = x.val ↔ (x.val+(m-(i.val+1)))%m = y.val := by
  have hm : 0 < m := by omega
  constructor
  · intro e
    rw [← e, Nat.mod_add_mod, show y.val+(i.val+1)+(m-(i.val+1)) = y.val+m by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt y.isLt]
  · intro e
    rw [← e, Nat.mod_add_mod, show x.val+(m-(i.val+1))+(i.val+1) = x.val+m by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt x.isLt]

lemma arc_asymm (hh : 2*h < m) {x y : Fin m} (hxy : arc h x y) : ¬ arc h y x := by
  obtain ⟨i,hi⟩ := hxy
  rintro ⟨j,hj⟩
  have e := hi.trans ((back hh x y j).mp hj).symm
  have := mod_inj (by omega) (by omega) e
  omega

lemma out_count (hh : 2*h < m) (x : Fin m) : (univ.filter (arc h x)).card = h := by
  let f : Fin h → Fin m := fun i => ⟨(x.val+(i.val+1))%m,Nat.mod_lt _ (by omega)⟩
  rw [image_count _ f,Fintype.card_fin]
  · intro i j e
    have he : (x.val+(i.val+1))%m = (x.val+(j.val+1))%m := congrArg Fin.val e
    have := mod_inj (by omega) (by omega) he
    omega
  · intro y
    simp only [arc,f,Fin.ext_iff]

lemma in_count (hh : 2*h < m) (x : Fin m) :
    (univ.filter (fun y => arc h y x)).card = h := by
  let f : Fin h → Fin m := fun i => ⟨(x.val+(m-(i.val+1)))%m,Nat.mod_lt _ (by omega)⟩
  rw [image_count _ f,Fintype.card_fin]
  · intro i j e
    have he : (x.val+(m-(i.val+1)))%m = (x.val+(m-(j.val+1)))%m := congrArg Fin.val e
    have := mod_inj (by omega) (by omega) he
    omega
  · intro y
    simp only [arc,f,Fin.ext_iff,back hh x y]

lemma arc_count (hh : 2*h < m) (x : Fin m) :
    (univ.filter (fun y => arc h x y ∨ arc h y x)).card = 2*h := by
  rw [filter_or,card_union_of_disjoint, out_count hh, in_count hh, two_mul]
  exact disjoint_left.mpr fun _ hu hv =>
    arc_asymm hh (mem_filter.mp hu).2 (mem_filter.mp hv).2

end Sharp.Blocks