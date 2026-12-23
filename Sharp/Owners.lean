import Sharp.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V}

structure Assignment (G : Graph V) where
  own : V → V → Prop
  asymm : ∀ {x y}, own x y → ¬ own y x

namespace Assignment
variable (A : Assignment G)

def paint : Coloring V (V ⊕ Sym2 V) where
  col x y := if A.own x y then .inl x else if A.own y x then .inl y else .inr s(x,y)
  symm x y := by
    by_cases h : A.own x y
    · simp [h,A.asymm h]
    by_cases k : A.own y x
    · simp [k,h]
    simp [k,h,Sym2.eq_swap]

omit [Fintype V] in
theorem paint_own {x y : V} (h : A.own x y) : A.paint.col x y = .inl x := by
  simp [paint,h]

omit [Fintype V] in
theorem collision {x u v : V} (hu : G.Adj x u) (hv : G.Adj x v) (hne : u ≠ v)
    (he : A.paint.col x u = A.paint.col x v) : A.own x u := by
  by_contra hn
  simp only [paint,if_neg hn] at he
  split_ifs at he <;> simp_all [hv.ne,Ne.symm hu.ne]

theorem mono {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ x, (univ.filter (A.own x)).card ≤ k) :
    Mono G A.paint k := by
  intro x i
  let s := @Finset.filter V (fun v => A.paint.col x v = i) (fun _ => Classical.propDecidable _) (nb G x)
  suffices s.card ≤ k by exact Nat.cast_le.mpr this
  by_cases hs : s.card ≤ 1
  · exact hs.trans hk
  apply le_trans _ (h x)
  apply card_le_card
  intro u hu
  have hw : ∃ v ∈ s, v ≠ u := by
    by_contra! hh
    have hsub : s ⊆ {u} := fun v hv => mem_singleton.mpr (hh v hv)
    exact hs (by simpa using card_le_card hsub)
  obtain ⟨v,hv,hvu⟩ := hw
  simp only [s,mem_filter] at hu hv
  obtain ⟨hu1,hu2⟩ := hu
  obtain ⟨hv1,hv2⟩ := hv
  exact mem_filter.mpr ⟨mem_univ _, A.collision (mem_nb.mp hu1) (mem_nb.mp hv1)
    hvu.symm (hu2.trans hv2.symm)⟩

lemma own_once {H : Graph V} (h : Factor G H) (hc : Compatible (same G A.paint) H)
    (x : V) : ((nb H x).filter (A.own x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
  obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
  have eu := mem_nb.mp hu1
  have ev := mem_nb.mp hv1
  by_contra hne
  exact hc x u v eu ev ⟨h.1 eu,h.1 ev,hne,(A.paint_own hu2).trans (A.paint_own hv2).symm⟩

/-- Charge every edge to at least one endpoint. The capacity at x can depend on
the part of the partition containing x. -/
theorem impossible (charge : V → V → Prop) (cap : V → ℕ)
    (cover : ∀ x y, G.Adj x y → charge x y ∨ charge y x)
    (small : ∑ x, cap x < Fintype.card V)
    (bound : ∀ H, Factor G H → Compatible (same G A.paint) H →
      ∀ x, ((nb H x).filter (charge x)).card ≤ cap x) :
    ¬ ∃ H, Factor G H ∧ Compatible (same G A.paint) H := by
  rintro ⟨H,hH,hc⟩
  let w (x y : V) := if H.Adj x y ∧ charge x y then 1 else (0 : ℕ)
  have hw : ∑ x, ∑ y, w x y ≤ ∑ x, cap x := by
    apply sum_le_sum
    intro x _
    simpa [nb,filter_filter,w, sum_boole] using bound H hH hc x
  have htwo : ∑ _x : V, (2 : ℕ) ≤ ∑ x, ∑ y, (w x y + w y x) := by
    apply sum_le_sum
    intro x _
    rw [← hH.2 x,nb, ← Nat.cast_id ((univ.filter (H.Adj x)).card), ← sum_boole]
    apply sum_le_sum
    intro y _
    by_cases he : H.Adj x y
    · rcases cover x y (hH.1 he) with h|h
      · simp [w,he,h]
      · simp [w,he,he.symm,h]
    · simp [he]
  simp only [sum_add_distrib, sum_const,card_univ,smul_eq_mul] at htwo
  rw [sum_comm (f := fun x y => w y x)] at htwo
  omega

end Assignment
end Sharp