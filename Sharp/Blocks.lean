import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical
namespace Sharp.Blocks

variable {a m h r q : ℕ}

lemma image_count {X Y : Type} [Fintype X] [Fintype Y] (p : Y → Prop)
    [DecidablePred p] (f : X → Y) (hf : Function.Injective f) (hp : ∀ y, p y ↔ ∃ x, f x = y) :
    (univ.filter p).card = Fintype.card X := by
  have : univ.filter p = univ.image f := by ext y; simp [hp]
  rw [this,card_image_of_injective _ hf,card_univ]

lemma mod_inj {x i j : ℕ} (hi : i < m) (hj : j < m)
    (he : (x+i)%m = (x+j)%m) : i = j := by
  have hm : 0 < m := by omega
  have aux (s t : ℕ) (hs : s < m) (ht : t < m)
      (e : (x+s)%m = (x+t)%m) : s ≤ t := by
    by_contra! h
    have ha := Nat.div_add_mod (x+s) m
    have hb := Nat.div_add_mod (x+t) m
    have hl : (x+t)/m < (x+s)/m := by
      by_contra! hle
      have := Nat.mul_le_mul_left m hle
      omega
    have := Nat.mul_le_mul_left m hl
    rw [Nat.mul_succ] at this
    omega
  exact le_antisymm (aux i j hi hj he) (aux j i hj hi he.symm)

def link (r : ℕ) (x : Fin a) (y : Fin m) :=
  ∃ i : Fin r, (x.val*r+i.val)%m = y.val

lemma row (hr : r ≤ m) (x : Fin a) :
    (univ.filter (link (m:=m) r x)).card = r := by
  by_cases hm : 0 < m
  · let f : Fin r → Fin m := fun i => ⟨(x.val*r+i.val)%m,Nat.mod_lt _ hm⟩
    rw [image_count _ f, Fintype.card_fin]
    · intro i j e
      exact Fin.ext (mod_inj (i.isLt.trans_le hr) (j.isLt.trans_le hr) (congrArg Fin.val e))
    · intro y
      simp only [link, f, Fin.ext_iff]
  · have : m = 0 := by omega
    subst m
    simp; omega

/-- The occurrences of y in the concatenated rows are exactly y + m*j < a*r. -/
def occ (a r : ℕ) (y : Fin m) := {j : ℕ // y.val + m*j < a*r}

lemma block_div (x i r : ℕ) (hi : i < r) : (x*r+i)/r = x := by
  rw [Nat.add_comm, Nat.mul_comm x, Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt hi, Nat.zero_add]

lemma columns (hr : 0 < r) (hrm : r ≤ m) (y : Fin m) :
    (a*r)/m ≤ (univ.filter (fun x : Fin a => link r x y)).card ∧
    (univ.filter (fun x : Fin a => link r x y)).card ≤ (a*r)/m + 1 := by
  let s := univ.filter (fun x : Fin a => link r x y)
  have hrep (x : Fin a) (hx : x ∈ s) :
      ∃ j, j ≤ (a*r)/m ∧ (y.val + m*j)/r = x.val := by
    obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
    have hx' := Nat.mul_le_mul_right r x.isLt
    rw [Nat.succ_mul] at hx'
    refine ⟨(x.val*r+i.val)/m,Nat.div_le_div_right (by omega), ?_⟩
    rw [← hi, Nat.mod_add_div, block_div _ _ _ i.isLt]
  constructor
  · let f : Fin (a*r/m) → Fin a := fun j =>
      ⟨(y.val+m*j.val)/r, (Nat.div_lt_iff_lt_mul hr).mpr (by
        have h := Nat.mul_le_mul_left m j.isLt
        rw [Nat.mul_succ] at h
        have := Nat.div_add_mod (a*r) m
        omega)⟩
    have hrp (j : Fin (a*r/m)) :
        (f j).val*r + (y.val+m*j.val)%r = y.val+m*j.val := by
      dsimp [f]
      rw [Nat.mul_comm, Nat.div_add_mod]
    have hym (j : Fin (a*r/m)) : (y.val+m*j.val)%m = y.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt y.isLt]
    have hinj : Function.Injective f := by
      intro i j e
      have hi := hrp i
      rw [e] at hi
      have he := mod_inj ((Nat.mod_lt (y.val+m*i.val) hr).trans_le hrm)
        ((Nat.mod_lt (y.val+m*j.val) hr).trans_le hrm) (x := (f j).val*r)
        (by rw [hi,hrp,hym,hym])
      have he' := hrp j
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)
    have hs : univ.image f ⊆ s := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, ⟨⟨_,Nat.mod_lt (y.val+m*j.val) hr⟩,
        (congrArg (· % m) (hrp j)).trans (hym j)⟩⟩
    simpa [card_image_of_injective _ hinj] using card_le_card hs
  · let f : ℕ → ℕ := fun j => (y.val+m*j)/r
    have hs : s.image Fin.val ⊆ (range (a*r/m+1)).image f := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨j,hj,he⟩ := hrep x hx
      exact mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩
    have := (card_le_card hs).trans card_image_le
    rwa [card_image_of_injective _ Fin.val_injective,card_range] at this

end Sharp.Blocks