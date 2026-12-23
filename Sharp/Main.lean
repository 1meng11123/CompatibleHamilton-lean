import Sharp.Reduction

namespace Sharp
variable {d l : ℝ}

/-- Lines 789–794. No extremal-case input for strict minimum degree. -/
theorem strict_wins (C : StrictCovers) (A : Absorption) (hd : 1/2 < d) (hu : d < 1)
    (hl : 0 ≤ l) (hb : l < f d) : Wins d l := by
  obtain ⟨η,hη,he⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ) < 1/12) (sub_pos.mpr hd))
  obtain ⟨he',he''⟩ := lt_min_iff.mp he
  have hx := mul_pos (show 0 < 1/2-η by linarith) (sub_pos.mpr he'')
  obtain ⟨N,hN⟩ := usual_from_residual A hd.le hu hl hb hη he' hx
    (strict_residual C hd hu hl hb)
  refine ⟨N,?_⟩
  intro V inst hn G hG F hF
  exact hN V hn G hG F hF (always_large hG he' he'')

/-- Lines 901–903, equality case. -/
theorem half_wins (R : RobustCovers) (A : Absorption) (E : Exceptional)
    (hl : 0 ≤ l) (hb : l < 1/6) : Wins (1/2) l := by
  obtain ⟨η,ξ,hη,he,hx,N,hN⟩ := E l hl hb
  obtain ⟨M,hM⟩ := usual_from_residual A (d:=1/2) le_rfl (by norm_num) hl
    (by rwa [f_half]) hη he hx (half_residual R hη he hx hl hb)
  refine ⟨max N M,?_⟩
  intro V inst hn G hG F hF
  by_cases h : Large G η ξ
  · exact hM V ((le_max_right _ _).trans hn) G hG F hF h
  · exact hN V ((le_max_left _ _).trans hn) G F hG hF h

/-- A conditional derivation of both theorems, independent of BDGL 1.6.
The four hypotheses are remaining results of the manuscript. -/
theorem main_from_sections (C : StrictCovers) (R : RobustCovers)
    (A : Absorption) (E : Exceptional) (hd : 1/2 ≤ d) (hu : d < 1) : Conclusion d := by
  apply close hd hu
  intro l hl hb
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    rw [f_half] at hb
    exact half_wins R A E hl hb
  · exact strict_wins C A h hu hl hb

theorem dirac_corollary (R : RobustCovers) (A : Absorption) (E : Exceptional)
    (ε : ℝ) (he : 0 < ε) (he' : ε < 1/6) : Wins (1/2) (1/6-ε) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ (V : Type) (_ : Fintype V), Fintype.card V = 6*m ∧
      ∃ G : Graph V, Dense G (1/2) ∧ ∃ F : System G, BoundedAt F m ∧ ¬ Hamilton F :=
  ⟨half_wins R A E (by linarith) (by linarith),dirac_bad⟩
end Sharp