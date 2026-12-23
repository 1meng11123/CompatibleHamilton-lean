import Sharp.Perfect
import Sharp.Fractional

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {M : V → Finset V} {b : ℕ}

namespace Transitions
variable (Q : Transitions F)
def marginal (v u : V) := ∑ w, Q.q v u w

lemma cost (a : V → ℝ) (v : V) (B : ℝ)
    (hc : ∀ u w, Q.q v u w ≠ 0 → a u + a w ≤ B) :
    ∑ u, Q.marginal v u * a u ≤ B := by
  have h : ∑ u, ∑ w, Q.q v u w * (a u + a w) ≤ ∑ u, ∑ w, Q.q v u w * B := by
    refine sum_le_sum fun u _ => sum_le_sum fun w _ => ?_
    by_cases he : Q.q v u w = 0
    · simp [he]
    exact mul_le_mul_of_nonneg_left (hc u w he) (Q.nonneg v u w)
  have eq : (∑ u, ∑ w, Q.q v u w * a w) = ∑ u, ∑ w, Q.q v u w * a u := by
    rw [sum_comm]
    exact sum_congr rfl fun w _ => sum_congr rfl fun u _ => by rw [Q.symm v u w]
  simp only [mul_add,sum_add_distrib] at h
  rw [eq] at h
  simp only [← sum_mul,Q.total] at h
  unfold marginal
  linarith

lemma global_cost (a : V → V → ℝ) (B : V → ℝ)
    (hc : ∀ v u w, Q.q v u w ≠ 0 → a v u + a v w ≤ B v)
    (he : ∀ v u, G.Adj v u → 0 ≤ a v u + a u v) : 0 ≤ ∑ v, B v := by
  have h : 0 ≤ ∑ v, ∑ u, Q.marginal v u * (a v u + a u v) := by
    apply sum_nonneg
    intro v _
    apply sum_nonneg
    intro u _
    by_cases e : G.Adj v u
    · exact mul_nonneg (sum_nonneg fun w _ => Q.nonneg v u w) (he v u e)
    have hm : Q.marginal v u = 0 := by
      apply sum_eq_zero
      intro w _
      by_contra hn
      exact e (Q.support _ _ _ hn).1
    simp [hm]
  have heq : (∑ v, ∑ u, Q.marginal v u * a u v) = ∑ v, ∑ u, Q.marginal v u * a v u := by
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      unfold marginal
      rw [Q.agree v u]
  simp only [mul_add,sum_add_distrib] at h
  rw [heq] at h
  have hle := sum_le_sum (s:=univ) fun v _ => Q.cost (a v) v (B v) (hc v)
  linarith

end Transitions

def marks (G : Graph V) (M : V → Finset V) : System G where
  bad v u w := G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ u ∈ M v ∧ w ∈ M v
  symm := fun h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2,h.2.2.2.1⟩
  valid := fun h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem marks_bound (G : Graph V) (hm : ∀ v, (M v).card ≤ b+1) :
    BoundedAt (marks G M) b := by
  intro v u _
  by_cases h : u ∈ M v
  · have hs : univ.filter ((marks G M).bad v u) ⊆ (M v).erase u := by
      intro w hw
      have h' := (mem_filter.mp hw).2
      exact mem_erase.mpr ⟨h'.2.2.1.symm,h'.2.2.2.2⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem h] at hc
    exact Nat.cast_le.mpr (hc.trans (Nat.sub_le_iff_le_add.mpr (hm v)))
  · simp [marks,h]

/-- Converse via the Hall score certificate, instead of splitting every marginal. -/
theorem paired_of_marks (Q : Transitions (marks G M)) : Paired G M := by
  by_contra h
  obtain ⟨k,hk,hw⟩ := hall_tags h
  let a (v u : V) : ℝ := (k v).price (bit M v u)
  have hh : 0 ≤ ∑ v, ((k v).W:ℝ) := by
    apply Q.global_cost a
    · intro v u w hn
      obtain ⟨hu,hw',hne,hnm⟩ := Q.support _ _ _ hn
      have hm : ¬ (u ∈ M v ∧ w ∈ M v) := fun h' => hnm ⟨hu,hw',hne,h'⟩
      have ht := (k v).h3
      unfold a
      exact_mod_cast (show (k v).price (bit M v u)+(k v).price (bit M v w) ≤ (k v).W by
        unfold Tag.price bit Tag.W
        split_ifs <;> first | omega | tauto)
    · intro v u e
      unfold a
      exact_mod_cast hk v u e
  exact not_lt.mpr hh (by exact_mod_cast hw)

/-- Proposition prop:dual, lines 336–373. -/
theorem criterion (hdeg : ∀ v, b+2 ≤ (nb G v).card) :
    (∀ F : System G, BoundedAt F b → Nonempty (Transitions F)) ↔
    (∀ M : V → Finset V, (∀ v, M v ⊆ nb G v) → (∀ v, (M v).card ≤ b+1) →
      Nonempty (Perfect G M)) := by
  constructor
  · intro h M _ hm
    obtain ⟨Q⟩ := h (marks G M) (marks_bound G hm)
    exact toPerfect (paired_of_marks Q)
  · intro h F hb
    apply transitions
    apply balanced_of_pairing F hb (fun v => card_pos.mp (by have := hdeg v; omega))
    intro M hs hm
    obtain ⟨P⟩ := h M hs (fun v => by exact_mod_cast hm v)
    exact ofPerfect P
end Sharp