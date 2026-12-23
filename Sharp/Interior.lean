import Sharp.Packing
import Sharp.LargeAbsorb
noncomputable section
namespace Sharp

/-- Below the breakpoint, d − 2l exceeds 1/10, so exactly the same
connecting and absorbing argument as at the endpoint applies. -/
theorem middle_wins {d l : ℝ} (hd : 1/2 < d) (hm : d ≤ 5/9)
    (hl : 0 ≤ l) (hb : l < f d) : Wins d l := by
  have hu : d < 1 := by linarith
  obtain ⟨η,hη,he⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/12) (sub_pos.mpr hd))
  obtain ⟨he',he''⟩ := lt_min_iff.mp he
  obtain ⟨α,hα,ha,hR⟩ := strict_residual (η:=η) (ξ:=(1/2-η)*(d-1/2-η))
    strict_covers hd hu hl hb
  have hx := mul_pos (show 0 < 1/2-η by linarith) (sub_pos.mpr he'')
  have hg : 2*l+1/10 ≤ d := by rw [f,if_pos hm] at hb;linarith
  obtain ⟨β,hβ,N,hN⟩ := large_absorption hd.le hl hg hη hx hα
  obtain ⟨M,hM⟩ := hR β hβ
  refine ⟨max N (2*M),?_⟩
  intro V inst hn G hG F hF
  obtain ⟨S,hs,hS⟩ := hN V ((le_max_left _ _).trans hn) G F hG hF (always_large hG he' he'')
  have hm : 2*(M:ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
  have hm' : (M:ℝ) ≤ S.card := by
    nlinarith [mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  exact hS (hM V G F S (by exact_mod_cast hm') hs hG hF (always_large hG he' he''))

theorem interior_wins {d l : ℝ} (hd : 1/2 < d) (hu : d < 1)
    (hl : 0 ≤ l) (hb : l < f d) : Wins d l := by
  rcases le_total d (5/9) with h|h
  · exact middle_wins hd h hl hb
  rw [f_upper_range h] at hb
  exact bdgl_range hd hu hb

/-- Both thresholds and the obstruction to a spanning 2-factor.
There are no remaining manuscript hypotheses in this range. -/
theorem interior {d : ℝ} (hd : 1/2 < d) (hu : d < 1) : Conclusion d :=
  close hd.le hu (fun _ => interior_wins hd hu)

/-- Modular statement used to assemble the endpoint proof. -/
def DiracAbsorption := ∀ l η ξ α : ℝ, 0 ≤ l → l < 1/6 → 0 < η → η < 1/12 →
  0 < ξ → 0 < α → α < 1/2 →
  ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
  ∀ (G : Graph V) (F : System G), Dense G (1/2) → BoundedAt F (l*Fintype.card V) →
  Large G η ξ → ∃ S : Finset V, (1-α)*Fintype.card V ≤ S.card ∧
    (Cover F S (β*S.card) → Hamilton F)

theorem endpoint_wins (A : DiracAbsorption) (E : Exceptional) {l : ℝ}
    (hl : 0 ≤ l) (hb : l < 1/6) : Wins (1/2) l := by
  obtain ⟨η,ξ,hη,he,hx,N,hN⟩ := E l hl hb
  obtain ⟨α,hα,ha,hR⟩ := half_residual robust_covers hη he hx hl hb
  obtain ⟨β,hβ,M,hM⟩ := A l η ξ α hl hb hη he hx hα ha
  obtain ⟨L,hL⟩ := hR β hβ
  refine ⟨max (max N M) (2*L),?_⟩
  intro V inst hn G hG F hF
  by_cases h : Large G η ξ
  · obtain ⟨S,hs,hS⟩ := hM V (by omega) G F hG hF h
    have hm : 2*(L:ℝ) ≤ Fintype.card V := by exact_mod_cast (le_max_right _ _).trans hn
    have hm' : (L:ℝ) ≤ S.card := by
      nlinarith [mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
    exact hS (hL V G F S (by exact_mod_cast hm') hs hG hF h)
  · exact hN V (by omega) G F hG hF h

theorem full_from_endpoint (A : DiracAbsorption) (E : Exceptional)
    {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) : Conclusion d := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    apply close le_rfl hu
    rw [f_half]
    exact fun _ => endpoint_wins A E
  · exact interior h hu

end Sharp