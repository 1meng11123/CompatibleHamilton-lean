import Sharp.Clone
import Sharp.Perfect
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V} {l d : ℝ}

private lemma including_empty (h : (0:ℝ) < Fintype.card V → Paired G M) :
    Nonempty (Perfect G M) := by
  apply toPerfect
  by_cases hn : Nonempty V
  · exact h (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr hn))
  exact ⟨Equiv.refl _,fun x => (hn ⟨x.1⟩).elim⟩

/-- Lemma 3.2(i), including the empty graph. -/
theorem clone_normal (_hl : 0 ≤ l) (_hs : ∀ v, M v ⊆ nb G v)
    (hm : ∀ v, ((M v).card : ℝ) ≤ l*Fintype.card V)
    (hd : 1/2 ≤ d) (hu : d < 1) (hg : Dense G d) (hf : l ≤ f d) :
    Nonempty (Perfect G M) :=
  including_empty fun hn => Sharp.clone_normal hn hg hd hu fun v =>
    (hm v).trans (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))

/-- Lemma 3.2(ii). The choice of τ is uniform in order, graph and marks. -/
theorem clone_robust {κ ε : ℝ} (hk : 0 < κ) (hk' : κ < 1/6)
    (he : 0 < ε) (he' : ε < 1/6) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (W : Type) [Fintype W] (H : Graph W)
    (A : W → Finset W) (l : ℝ), 0 ≤ l → (∀ v, A v ⊆ nb H v) →
    (∀ v, ((A v).card : ℝ) ≤ l*Fintype.card W) →
    Dense H (1/2-τ) → IndependenceBound H (1/2-κ) → l ≤ 1/6-ε →
    Nonempty (Perfect H A) := by
  refine ⟨κ*ε/4, by positivity, ?_⟩
  intro W inst H A l _ _ hm hg hi hl
  apply including_empty
  intro hn
  exact Sharp.clone_robust hn hg hi hk he he' (by positivity) (by nlinarith)
    (by nlinarith) le_rfl fun v =>
      (hm v).trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
end Sharp.Paper
