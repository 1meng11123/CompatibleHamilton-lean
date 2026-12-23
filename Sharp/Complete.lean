import Sharp.DenseCut
import Sharp.Usual

noncomputable section
namespace Sharp
open Link

/-- Both alternatives following the failure of the large-pair condition. -/
theorem exceptional : Exceptional := by
  intro l _ hl
  obtain ⟨ζ,β,hz,hz',N,hN⟩ := supplies
  let a := ζ^2/10000
  have ha : 0 < a := by unfold a;positivity
  have ha' : a < 1/12 := by unfold a;nlinarith
  refine ⟨a,a,ha,ha',ha,N,?_⟩
  intro V inst hn G F hd hb hf
  have hb' : BoundedAt F (Fintype.card V/6:ℝ) := bound_up hb
    (by linarith [mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))])
  have t := hN V hn G F hb'
  obtain ⟨A,B,Z,h,h'⟩ := dichotomy (by linarith [t.big]) hz (by linarith) rfl hd hf
  rcases h' with ⟨ha,hb⟩|⟨ha,hb,hc⟩
  · exact sparse t hd h ha hb
  · exact almost hd hb' h ha hb hc hz' (hN V hn)

theorem dirac_wins {l : ℝ} (hl : 0 ≤ l) (hb : l < 1/6) : Wins (1/2) l :=
  endpoint_wins dirac_absorption exceptional hl hb

theorem dirac (ε : ℝ) (he : 0 < ε) (he' : ε < 1/6) : Wins (1/2) (1/6-ε) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ (V : Type) (_ : Fintype V), Fintype.card V = 6*m ∧
      ∃ G : Graph V, Dense G (1/2) ∧ ∃ F : System G, BoundedAt F m ∧ ¬ Hamilton F :=
  ⟨dirac_wins (by linarith) (by linarith),dirac_bad⟩

theorem wins {d l : ℝ} (hd : 1/2 ≤ d) (hu : d < 1)
    (hl : 0 ≤ l) (hb : l < f d) : Wins d l := by
  rcases eq_or_lt_of_le hd with h|h
  · subst d
    rw [f_half] at hb
    exact dirac_wins hl hb
  · exact interior_wins h hu hl hb

/-- Theorems main and pc, including the equality case and the sharpness construction. -/
theorem full {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    mu d = f d ∧ muPC d = f d ∧ Obstructions d (f d) :=
  full_from_endpoint dirac_absorption exceptional hd hu

theorem dirac_value : mu (1/2) = 1/6 ∧ muPC (1/2) = 1/6 := by
  obtain ⟨h,h',_⟩ := full le_rfl (by norm_num)
  rw [f_half] at h h'
  exact ⟨h,h'⟩
end Sharp