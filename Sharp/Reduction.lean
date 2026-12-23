import Sharp.Density
import Sharp.External
import Sharp.Finite

open Finset
open scoped Classical
noncomputable section
namespace Sharp

/-- Prop. cover(i), used on the remaining vertices S. -/
def StrictCovers := ∀ d l : ℝ, 1/2 < d → d < 1 → 0 ≤ l → l < f d →
  ∀ β : ℝ, 0 < β → ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G)
  (S : Finset V), N ≤ S.card → DenseOn G S d → BoundedAt F (l*S.card) → Cover F S (β*S.card)

/-- Prop. cover(ii). The choice of τ precedes β. The ordered count doubles e(U). -/
def RobustCovers := ∀ κ ε q : ℝ, 0 < κ → κ < 1/6 → 0 < ε → ε < 1/6 → 0 < q →
  ∃ τ : ℝ, 0 < τ ∧ ∀ β : ℝ, 0 < β → ∃ N : ℕ, ∀ (V : Type) [Fintype V]
  (G : Graph V) (F : System G) (S : Finset V), N ≤ S.card → DenseOn G S (1/2-τ) →
  BoundedAt F ((1/6-ε)*S.card) →
  (∀ U ⊆ S, (1/2-κ)*S.card ≤ U.card → q*(S.card:ℝ)^2 ≤ ordered G U U) →
  Cover F S (β*S.card)

/-- Only the consequence needed from lines 767–769 with no prescribed paths.
S is the complement of the vertices used by the absorber. -/
def Absorption := ∀ d l η ξ α : ℝ, 1/2 ≤ d → d < 1 → 0 ≤ l → 2*l < d →
  0 < η → η < 1/12 → 0 < ξ → 0 < α → α < 1 →
  ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
  ∀ (G : Graph V) (F : System G), Dense G d → BoundedAt F (l*Fintype.card V) →
  Large G η ξ → ∃ S : Finset V, (1-α)*Fintype.card V ≤ S.card ∧
    (Cover F S (β*S.card) → Hamilton F)

/-- Remaining Dirac cases of section 7, including the stability reduction. -/
def Exceptional := ∀ l : ℝ, 0 ≤ l → l < 1/6 → ∃ η ξ : ℝ, 0 < η ∧ η < 1/12 ∧
  0 < ξ ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
  ∀ (G : Graph V) (F : System G), Dense G (1/2) → BoundedAt F (l*Fintype.card V) →
  ¬ Large G η ξ → Hamilton F

variable {d l η ξ : ℝ}
def Residual (d l η ξ α : ℝ) := ∀ β : ℝ, 0 < β → ∃ N : ℕ,
  ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G) (S : Finset V),
  N ≤ S.card → (1-α)*Fintype.card V ≤ S.card → Dense G d →
  BoundedAt F (l*Fintype.card V) → Large G η ξ → Cover F S (β*S.card)

lemma slack {l' a : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hl' : l < l') :
    ∃ α : ℝ, 0 < α ∧ α < 1/2 ∧ α ≤ a ∧ l ≤ l'*(1-α) := by
  have hp : 0 < l' := by linarith
  obtain ⟨α,hα,h⟩ := exists_between (show 0 < min (1/2) (min a ((l'-l)/l'))
    from lt_min (by norm_num) (lt_min ha (div_pos (by linarith) hp)))
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ hp] at h
  exact ⟨α,hα,h.1,h.2.1.le,by linarith [h.2.2]⟩

lemma strict_residual (C : StrictCovers) (hd : 1/2 < d) (hu : d < 1)
    (hl : 0 ≤ l) (hb : l < f d) : ∃ α, 0 < α ∧ α < 1/2 ∧ Residual d l η ξ α := by
  obtain ⟨d',l',hd',hd'',hl',hb'⟩ := strict_slack hd hb
  obtain ⟨α,hα,ha,h1,h2⟩ := slack (sub_pos.mpr hd'') hl hl'
  refine ⟨α,hα,ha,?_⟩
  intro β hβ
  obtain ⟨N,hN⟩ := C d' l' hd' (hd''.trans hu) (hl.trans hl'.le) hb' β hβ
  refine ⟨N,?_⟩
  intro V inst G F S hn hs hG hF _
  exact hN V G F S hn (residual_density hG hs (by linarith) (by linarith))
    (residual_bound hF hs (by linarith) h2)

lemma half_residual (C : RobustCovers) (hη : 0 < η) (he : η < 1/12) (hx : 0 < ξ)
    (hl : 0 ≤ l) (hb : l < 1/6) : ∃ α, 0 < α ∧ α < 1/2 ∧ Residual (1/2) l η ξ α := by
  let ε := (1/6-l)/2
  obtain ⟨τ,hτ,hC⟩ := C (η/2) ε ξ (by linarith) (by linarith)
    (by unfold ε; linarith) (by unfold ε; linarith) hx
  obtain ⟨α,hα,ha,h1,h2⟩ := slack (lt_min hτ hη) hl (show l < 1/6-ε by unfold ε; linarith)
  obtain ⟨ht,he'⟩ := le_min_iff.mp h1
  refine ⟨α,hα,ha,?_⟩
  intro β hβ
  obtain ⟨N,hN⟩ := hC β hβ
  refine ⟨N,?_⟩
  intro V inst G F S hn hs hG hF hL
  apply hN V G F S hn _ (residual_bound hF hs (by unfold ε; linarith) h2)
  · intro U _ hU
    have hn' := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
    have heq : 1/2-η ≤ (1/2-η/2)*(1-α) := by nlinarith
    have hU' : (1/2-η)*Fintype.card V ≤ U.card := by
      apply le_trans _ hU
      have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1/2-η/2 by linarith)
      linarith [mul_le_mul_of_nonneg_right heq hn']
    apply le_trans _ (hL U U hU' hU')
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (card_le_univ S)) 2) hx.le
  · intro v hv
    have h := residual_density (d':=1/2-α) hG hs (by linarith) le_rfl v hv
    apply le_trans _ h
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

def Usual (d l η ξ : ℝ) := ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
  ∀ G : Graph V, Dense G d → ∀ F : System G, BoundedAt F (l*Fintype.card V) →
  Large G η ξ → Hamilton F

lemma usual_from_residual (A : Absorption) (hd : 1/2 ≤ d) (hu : d < 1)
    (hl : 0 ≤ l) (hb : l < f d) (hη : 0 < η) (he : η < 1/12) (hx : 0 < ξ)
    (h : ∃ α, 0 < α ∧ α < 1/2 ∧ Residual d l η ξ α) : Usual d l η ξ := by
  obtain ⟨α,hα,ha,hR⟩ := h
  obtain ⟨β,hβ,N,hN⟩ := A d l η ξ α hd hu hl (by linarith [(f_bounds hd hu).2])
    hη he hx hα (by linarith)
  obtain ⟨M,hM⟩ := hR β hβ
  refine ⟨max N (2*M),?_⟩
  intro V inst hn G hG F hF hL
  obtain ⟨S,hs,hS⟩ := hN V ((le_max_left _ _).trans hn) G F hG hF hL
  have hm : 2*(M:ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
  have hm' : (M:ℝ) ≤ S.card := by
    nlinarith [mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  exact hS (hM V G F S (by exact_mod_cast hm') hs hG hF hL)
end Sharp