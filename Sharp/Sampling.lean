import Sharp.Main
import Sharp.Average
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset
open scoped Classical
noncomputable section
namespace Sharp

def spreadCap (n : ℕ) : ℝ := 4 * (Real.log n)^4 / (n:ℝ)^2

/-- The retained successful samples have size at least the threshold L for
cor:frac. No transition or path existence is part of either sampling statement. -/
def StrictSampling := ∀ d l d' l' : ℝ, 1/2 < d' → d' < d → d < 1 → 0 ≤ l → l < l' →
  ∀ (L : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ (V : Type) [Fintype V]
  (G : Graph V) (F : System G) (S : Finset V), N ≤ S.card →
  DenseOn G S d → BoundedAt F (l*S.card) →
  ∃ B : Samples S δ (spreadCap S.card), ∀ i, L ≤ (B.T i).card ∧
    Dense (restrictG G (B.T i)) d' ∧
    BoundedAt (restrictF F (B.T i)) (l'*(B.T i).card)

def RobustSampling := ∀ κ ε q τ : ℝ, 0 < κ → κ < 1/6 → 0 < ε → ε < 1/6 → 0 < q → 0 < τ →
  ∀ (L : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ (V : Type) [Fintype V]
  (G : Graph V) (F : System G) (S : Finset V), N ≤ S.card →
  DenseOn G S (1/2-τ/2) → BoundedAt F ((1/6-ε)*S.card) →
  (∀ U ⊆ S, (1/2-κ)*S.card ≤ U.card → q*(S.card:ℝ)^2 ≤ ordered G U U) →
  ∃ B : Samples S δ (spreadCap S.card), ∀ i, L ≤ (B.T i).card ∧
    Dense (restrictG G (B.T i)) (1/2-τ) ∧
    IndependenceBound (restrictG G (B.T i)) (1/2-κ/2) ∧
    BoundedAt (restrictF F (B.T i)) ((1/6-ε/2)*(B.T i).card)

/-- Consequence of lem:walk and the final singleton completion in prop:cover. -/
def SpreadPacking := ∀ β : ℝ, 0 < β → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
  ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G) (S : Finset V),
  N ≤ S.card → Spread F S δ (spreadCap S.card) → Cover F S (β*S.card)

theorem covers_strict (s : StrictSampling) (p : SpreadPacking) : StrictCovers := by
  intro d l hd hu hl hb β hβ
  obtain ⟨d',l',hd',hd'',hl',hb'⟩ := strict_slack hd hb
  obtain ⟨L,hL⟩ := fractional hd'.le (hd''.trans hu) hb'
  obtain ⟨δ,hδ,M,hM⟩ := p β hβ
  obtain ⟨N,hN⟩ := s d l d' l' hd' hd'' hu hl hl' L δ hδ
  refine ⟨max M N,?_⟩
  intro V inst G F S hn hG hF
  apply hM V G F S ((le_max_left _ _).trans hn)
  obtain ⟨B,hB⟩ := hN V G F S ((le_max_right _ _).trans hn) hG hF
  apply average B (by unfold spreadCap; positivity)
  intro i
  obtain ⟨hi,hgi,hfi⟩ := hB i
  apply hL (B.T i) (by simpa using hi) _ hgi
  simpa using hfi

theorem covers_robust (s : RobustSampling) (p : SpreadPacking) : RobustCovers := by
  intro κ ε q hk hk' he he' hq
  obtain ⟨τ,hτ,L,hL⟩ := fractional_robust (κ:=κ/2) (ε:=ε/2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨τ/2,by linarith,?_⟩
  intro β hβ
  obtain ⟨δ,hδ,M,hM⟩ := p β hβ
  obtain ⟨N,hN⟩ := s κ ε q τ hk hk' he he' hq hτ L δ hδ
  refine ⟨max M N,?_⟩
  intro V inst G F S hn hG hF hU
  apply hM V G F S ((le_max_left _ _).trans hn)
  obtain ⟨B,hB⟩ := hN V G F S ((le_max_right _ _).trans hn) hG hF hU
  apply average B (by unfold spreadCap; positivity)
  intro i
  obtain ⟨hi,hgi,hai,hfi⟩ := hB i
  apply hL (B.T i) (by simpa using hi) _ hgi hai
  simpa using hfi

theorem main_from_sampling (s : StrictSampling) (t : RobustSampling)
    (p : SpreadPacking) (a : Absorption) (e : Exceptional)
    {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) : Conclusion d :=
  main_from_sections (covers_strict s p) (covers_robust t p) a e hd hu
end Sharp