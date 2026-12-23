import Sharp.Transitions
import Sharp.Clone

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
variable {d l : ℝ}

lemma nb_nonempty (hd : Dense G d) (hd' : 0 < d) (hn : (0:ℝ) < Fintype.card V)
    (x : V) : (nb G x).Nonempty := by
  have he := (mul_pos hd' hn).trans_le (hd x)
  exact card_pos.mp (by exact_mod_cast he)

theorem fractional_finite (hd : Dense G d) (hlo : 1/2 ≤ d) (hu : d < 1)
    (hn : (0:ℝ) < Fintype.card V) {b : ℝ} (hb : BoundedAt F b)
    (hg : b+1 ≤ f d*Fintype.card V) : Nonempty (Transitions F) := by
  apply transitions
  apply balanced_of_pairing F hb (nb_nonempty hd (by linarith) hn)
  intro M _ hM
  exact clone_normal hn hd hlo hu fun v => (hM v).trans hg

theorem fractional (hlo : 1/2 ≤ d) (hu : d < 1) (hl : l < f d) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V → ∀ G : Graph V,
    Dense G d → ∀ F : System G, BoundedAt F (l*Fintype.card V) → Nonempty (Transitions F) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (f d-l))
  have hp := sub_pos.mpr hl
  refine ⟨N,?_⟩
  intro W inst hn H hd F hb
  have hg := (div_lt_iff₀ hp).mp (hN.trans_le (Nat.cast_le.mpr hn))
  exact fractional_finite hd hlo hu ((one_div_pos.mpr hp).trans
    (hN.trans_le (Nat.cast_le.mpr hn))) hb (by linarith)

theorem fractional_robust {κ ε : ℝ} (hk : 0 < κ) (hk' : κ < 1/6)
    (he : 0 < ε) (he' : ε < 1/6) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
    ∀ G : Graph V, Dense G (1/2-τ) → IndependenceBound G (1/2-κ) →
    ∀ F : System G, BoundedAt F ((1/6-ε)*Fintype.card V) → Nonempty (Transitions F) := by
  let τ := κ*(ε/2)/4
  have ht : 0 < τ := by unfold τ; positivity
  have hτ : τ ≤ κ/4 := by unfold τ; nlinarith
  have hτε : τ ≤ ε/2 := by unfold τ; nlinarith
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  refine ⟨τ,ht,N,?_⟩
  intro W inst hn H hd hi F hb
  have hn' := hN.trans_le (Nat.cast_le.mpr hn)
  have hp := (show 0 < 2/ε by positivity).trans hn'
  apply transitions
  apply balanced_of_pairing F hb (nb_nonempty hd (by linarith) hp)
  intro M _ hM
  apply clone_robust (ε:=ε/2) hp hd hi hk (by linarith) (by linarith) ht.le hτ hτε le_rfl
  intro v
  linarith [hM v,(div_lt_iff₀ he).mp hn']
end Sharp