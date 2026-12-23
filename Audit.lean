import Sharp
open Sharp

/-- Check the formula against the branches in main.tex, without using
Conclusion or the names mu, muPC, f on the right. -/
theorem formula_strict {d : ℝ} (hd : 1/2 < d) (hu : d < 1) :
    let y := if d ≤ 5/9 then d-1/3 else (d+Real.sqrt (2*d-1))/4
    sSup {c : ℝ | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → Wins d l} = y ∧
    sSup {c : ℝ | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → WinsPC d l} = y := by
  obtain ⟨h,h',_⟩ := interior hd hu
  exact ⟨h,h'⟩

theorem explicit_all {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1)
    (n : ℕ) (hn : 1 ≤ n) (hgap : 4 < (1-opt d-d)*n) :
    ExampleAt n d (f d * n + 24) := by
  rw [← opt_eq hd]
  obtain ⟨h,h',h''⟩ := opt_valid hd hu
  exact construction_explicit hd hu h h' h'' hn hgap

#print axioms formula_strict
#print axioms explicit_all
#print axioms Sharp.upper
#print axioms Sharp.high_density
#print axioms Sharp.criterion
#print axioms Sharp.clone_normal
#print axioms Sharp.clone_robust
#print axioms Sharp.fractional
#print axioms Sharp.fractional_robust
#print axioms Sharp.PartialQ.stationary
#print axioms Sharp.spread_strict
#print axioms Sharp.spread_robust
#print axioms Sharp.strict_covers
#print axioms Sharp.robust_covers
#print axioms Sharp.interior_wins
#print axioms Sharp.interior
#print axioms Sharp.dirac_bad
#print axioms Sharp.finite_formula
#print axioms Sharp.dirac_exact
#check Sharp.endpoint_wins
#check Sharp.full_from_endpoint
#print axioms Sharp.full_from_endpoint
#print Sharp.BDGL_1_6

#print Sharp.PSou_2_2
#print Sharp.DiracAbsorption
#print Sharp.Exceptional
#print axioms Sharp.Cross.balanced_covers

/-- The literal two-branch formula at both suprema, on the closed left endpoint. -/
theorem formula_all {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    let y := if d ≤ 5/9 then d-1/3 else (d+Real.sqrt (2*d-1))/4
    sSup {c : ℝ | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → Wins d l} = y ∧
    sSup {c : ℝ | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → WinsPC d l} = y := by
  obtain ⟨h,h',_⟩ := Sharp.full hd hu
  exact ⟨h,h'⟩

theorem endpoint_all {l : ℝ} (hl : 0 ≤ l) (hb : l < 1/6) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
      ∀ G : Graph V, Dense G (1/2) → ∀ F : System G,
      BoundedAt F (l * Fintype.card V) →
      ∃ H, H ≤ G ∧ (∀ x, (nb H x).card = 2) ∧ H.Connected ∧ Compatible F H := by
  obtain ⟨N,hN⟩ := Sharp.dirac_wins hl hb
  refine ⟨N,?_⟩
  intro V inst hn G hd F hf
  obtain ⟨H,⟨h,d⟩,c,q⟩ := hN V hn G hd F hf
  exact ⟨H,h,d,c,q⟩

#check formula_all
#check endpoint_all
#check Sharp.full
#check Sharp.dirac
#check Sharp.dirac_value
#check Sharp.wins
#check Sharp.finite_window
#print Sharp.Window
#check Sharp.relaxed
#check Sharp.mu_limit
#check Sharp.weighted_all
#check Sharp.finite_formula
#print axioms Sharp.Link.join
#print axioms Sharp.Link.absorb
#print axioms Sharp.Link.dichotomy
#print axioms Sharp.Link.balance
#print axioms Sharp.Link.prescribe
#print axioms Sharp.Link.sparse
#print axioms Sharp.Link.almost
#print axioms Sharp.dirac_absorption
#print axioms Sharp.exceptional
#print axioms Sharp.middle_wins
#print axioms Sharp.dirac_wins
#print axioms Sharp.dirac
#print axioms Sharp.dirac_value
#print axioms endpoint_all
#print axioms Sharp.wins
#print axioms Sharp.full
#print axioms formula_all
#print axioms Sharp.weighted_all
#print axioms Sharp.relaxed
#print axioms Sharp.finite_window
#print axioms Sharp.mu_limit

/-- A separate specialization that does not pass through the high-density case. -/
theorem lower_range {d : ℝ} (hd : 1/2 ≤ d) (hu : d ≤ 5/9) :
    mu d = d-1/3 ∧ muPC d = d-1/3 := by
  have hw : ∀ l, 0 ≤ l → l < f d → Wins d l := by
    intro l hl hb
    rcases eq_or_lt_of_le hd with h|h
    · subst d;rw [f_half] at hb;exact dirac_wins hl hb
    exact middle_wins h hu hl hb
  obtain ⟨h,h',_⟩ := Sharp.close hd (by linarith) hw
  rw [h,h',f,if_pos hu]
  exact ⟨rfl,rfl⟩

theorem dirac_threshold : mu (1/2) = 1/6 ∧ muPC (1/2) = 1/6 := by
  norm_num at *
  convert lower_range le_rfl (by norm_num) using 2 <;> norm_num

#check lower_range
#check dirac_threshold
#print axioms lower_range
#print axioms dirac_threshold