import Sharp.Threshold

noncomputable section
namespace Sharp

/-- Behague, Di Braccio, Granet & Lo, arXiv:2603.21984, Theorem 1.6,
as cited at main.tex 197–203. Only the strict-density case is applicable. -/
axiom BDGL_1_6 (d ρ : ℝ) (hd : 1/2 < d) (hu : d < 1) (hρ : 0 < ρ) :
  Wins d ((1-ρ)*((d+√(2*d-1))/4))

theorem bdgl_range {d l : ℝ} (hd : 1/2 < d) (hu : d < 1)
    (hl : l < (d+√(2*d-1))/4) : Wins d l := by
  let a := (d+√(2*d-1))/4
  have ha : 0 < a := by unfold a; linarith [Real.sqrt_nonneg (2*d-1)]
  have hp : 0 < 1-l/a := sub_pos.mpr ((div_lt_one ha).mpr hl)
  have h := BDGL_1_6 d _ hd hu hp
  change Wins d ((1-(1-l/a))*a) at h
  rwa [sub_sub_cancel,div_mul_cancel₀ _ ha.ne'] at h

theorem high_density {d : ℝ} (hd : 5/9 ≤ d) (hu : d < 1) : Conclusion d := by
  apply close (by linarith) hu
  intro l _ hl
  rw [f_upper_range hd] at hl
  exact bdgl_range (by linarith) hu hl

theorem join_point : mu (5/9) = 2/9 ∧ muPC (5/9) = 2/9 := by
  obtain ⟨h,h',_⟩ := high_density (d:=5/9) le_rfl (by norm_num)
  rw [h,h']
  norm_num [f]

end Sharp