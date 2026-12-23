import Sharp.Stability
import Sharp.Smooth
import Sharp.Assembly

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S : Finset V} {b η δ : ℝ}

theorem spread_direct (hδ : 0 ≤ δ) (ht : 0 < η*S.card) (hb : BoundedAt F b)
    (hs : StableFractional G S b (η*S.card))
    (hc : 4/(η*S.card)^2 ≤ spreadCap S.card) : Spread F S δ (spreadCap S.card) := by
  obtain ⟨Q,hQ,hc',hS⟩ := spread_of_stability hδ ht hb hs
  exact ⟨Q,hQ,fun v u w => (hc' v u w).trans hc,hS⟩

/-- A deterministic substitute for the sampling part of prop:cover(i). -/
theorem spread_strict {d l : ℝ} (hd : 1/2 < d) (hu : d < 1) (hl : l < f d) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G)
    (S : Finset V), N ≤ S.card → DenseOn G S d → BoundedAt F (l*S.card) →
    Spread F S 0 (spreadCap S.card) := by
  obtain ⟨η,he,N,hN⟩ := stable_strict hd hu hl
  obtain ⟨M,hM⟩ := log_cutoff he
  refine ⟨max M N,?_⟩
  intro W inst G F S hn hG hF
  obtain ⟨ht,hc⟩ := hM S.card ((le_max_left _ _).trans hn)
  exact spread_direct le_rfl ht hF (hN W G S ((le_max_right _ _).trans hn) hG) hc

theorem spread_robust {κ ε q : ℝ} (hk : 0 < κ) (hk' : κ < 1/6) (he : 0 < ε)
    (he' : ε < 1/6) (hq : 0 < q) : ∃ τ : ℝ, 0 < τ ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G) (S : Finset V),
    N ≤ S.card → DenseOn G S (1/2-τ) → BoundedAt F ((1/6-ε)*S.card) →
    (∀ U ⊆ S, (1/2-κ)*S.card ≤ U.card → q*(S.card:ℝ)^2 ≤ ordered G U U) →
    Spread F S 0 (spreadCap S.card) := by
  obtain ⟨τ,η,ht,hη,N,hN⟩ := stable_robust hk hk' he he' hq
  obtain ⟨M,hM⟩ := log_cutoff hη
  refine ⟨τ,ht,max M N,?_⟩
  intro W inst G F S hn hG hF hU
  obtain ⟨hp,hc⟩ := hM S.card ((le_max_left _ _).trans hn)
  exact spread_direct le_rfl hp hF (hN W G S ((le_max_right _ _).trans hn) hG hU) hc

lemma weaken_spread (h : Spread F S 0 (spreadCap S.card)) (hδ : 0 ≤ δ) :
    Spread F S δ (spreadCap S.card) := by
  obtain ⟨Q,hQ,hq,hS⟩ := h
  exact ⟨Q,le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hδ 1) (Nat.cast_nonneg _)) hQ,
    hq,hS⟩

theorem direct_strict (p : SpreadPacking) : StrictCovers := by
  intro d l hd hu _ hl β hβ
  obtain ⟨N,hN⟩ := spread_strict hd hu hl
  obtain ⟨δ,hδ,M,hM⟩ := p β hβ
  refine ⟨max N M,?_⟩
  intro W inst G F S hn hG hF
  exact hM W G F S ((le_max_right _ _).trans hn)
    (weaken_spread (hN W G F S ((le_max_left _ _).trans hn) hG hF) hδ.le)

theorem direct_robust (p : SpreadPacking) : RobustCovers := by
  intro κ ε q hk hk' he he' hq
  obtain ⟨τ,ht,N,hN⟩ := spread_robust hk hk' he he' hq
  refine ⟨τ,ht,?_⟩
  intro β hβ
  obtain ⟨δ,hδ,M,hM⟩ := p β hβ
  refine ⟨max N M,?_⟩
  intro W inst G F S hn hG hF hU
  exact hM W G F S ((le_max_right _ _).trans hn)
    (weaken_spread (hN W G F S ((le_max_left _ _).trans hn) hG hF hU) hδ.le)

theorem direct_main (w : WalkRealization) (a : Absorption) (e : Exceptional)
    {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) : Conclusion d :=
  main_from_sections (direct_strict (packing_of_realization w))
    (direct_robust (packing_of_realization w)) a e hd hu

theorem direct_interior (w : WalkRealization) (a : Absorption)
    {d : ℝ} (hd : 1/2 < d) (hu : d < 1) : Conclusion d :=
  close hd.le hu (fun _ => strict_wins (direct_strict (packing_of_realization w)) a hd hu)
end Sharp