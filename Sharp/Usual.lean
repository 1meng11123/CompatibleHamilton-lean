import Sharp.Interior
noncomputable section
namespace Sharp

theorem dirac_absorption : DiracAbsorption := by
  intro l η ξ α hl hb hη _ hξ hα _
  exact large_absorption le_rfl hl (by linarith) hη hξ hα

theorem dirac_from_exceptional (E : Sharp.Exceptional) {l : ℝ}
    (hl : 0 ≤ l) (hb : l < 1/6) : Wins (1/2) l :=
  endpoint_wins dirac_absorption E hl hb
end Sharp