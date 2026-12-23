import Sharp.Sampling
import Sharp.Nibble

open Finset
noncomputable section
namespace Sharp

/-- Missing part of lem:walk. Obtain a nearly regular hypergraph of good
paths from a spread fractional system, before the matching theorem. -/
def WalkRealization := ∀ k : ℕ, 3 ≤ k → ∀ γ : ℝ, 0 < γ → ∀ L : ℕ,
  ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V)
  (F : System G) (S : Finset V), N ≤ S.card → Spread F S δ (spreadCap S.card) →
    ∃ (H : Finset (Finset V)) (D : ℕ), L ≤ D ∧ D ≤ S.card ∧
      AlmostRegular S H k D γ ∧ ∀ T ∈ H, PathOn F T

theorem packing_of_realization (w : WalkRealization) : SpreadPacking := by
  intro β hβ
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (2/β))
  obtain ⟨hk',hk''⟩ := max_lt_iff.mp hk
  have hk3 : 3 ≤ k := by exact_mod_cast (show 2 < k by exact_mod_cast hk')
  obtain ⟨γ,hγ,L,hL⟩ := nibble_cover hβ hk'' (by omega)
  obtain ⟨δ,hδ,N,hN⟩ := w k hk3 γ hγ L
  refine ⟨δ,hδ,N,?_⟩
  intro V inst G F S hn h
  obtain ⟨H,D,hD,hD',hreg,hpath⟩ := hN V G F S hn h
  exact hL V G F S H D hD hD' hreg hpath

/-- Conditional full-domain result. In the strict-density range the robust
sampling and exceptional inputs drop out (see strict_from_inputs). -/
theorem main_from_inputs (s : StrictSampling) (t : RobustSampling)
    (w : WalkRealization) (a : Absorption) (e : Exceptional)
    {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) : Conclusion d :=
  main_from_sampling s t (packing_of_realization w) a e hd hu

theorem strict_from_inputs (s : StrictSampling) (w : WalkRealization) (a : Absorption)
    {d : ℝ} (hd : 1/2 < d) (hu : d < 1) : Conclusion d :=
  close hd.le hu (fun _ => strict_wins (covers_strict s (packing_of_realization w)) a hd hu)

theorem half_from_inputs (t : RobustSampling) (w : WalkRealization)
    (a : Absorption) (e : Exceptional) : Conclusion (1/2) := by
  apply close le_rfl (by norm_num)
  intro l hl hb
  rw [f_half] at hb
  exact half_wins (covers_robust t (packing_of_realization w)) a e hl hb
end Sharp