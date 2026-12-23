import Sharp.Complete
import Sharp.Relax
open Filter Topology
noncomputable section
namespace Sharp

/-- The two spanning-factor thresholds and the two fractional thresholds. -/
theorem relaxed {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    sSup (region (FactorWins d)) = f d ∧ sSup (region (FactorWinsPC d)) = f d ∧
    sSup (region (StarWins d)) = f d ∧ sSup (region (StarWinsPC d)) = f d := by
  have h (l) (hl : 0 ≤ l) (hb : l < f d) := (wins hd hu hl hb).factor
  exact ⟨relaxed_value hd hu _ h (fun _ g => g.star.pc),
    relaxed_value hd hu _ (fun l hl hb => (h l hl hb).pc) (fun _ g => g.star),
    relaxed_value hd hu _ (fun l hl hb => (h l hl hb).star) (fun _ g => g.pc),
    relaxed_value hd hu _ (fun l hl hb => (h l hl hb).star.pc) (fun _ g => g)⟩

/-- The ε form of the asymptotic sandwich. Both integer maxima exist. -/
theorem finite_window {d ε : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Window d ε n := by
  obtain ⟨l,h,h'⟩ := exists_between (max_lt (f_bounds hd hu).1 (sub_lt_self _ he))
  exact integral_window hd hu (le_of_lt (max_lt_iff.mp h).1) (max_lt_iff.mp h).2
    (wins hd hu (max_lt_iff.mp h).1.le h')

theorem mu_limit : Tendsto mu (𝓝[<] (1:ℝ)) (𝓝 (1/2)) := by
  have h : Tendsto f (𝓝[<] (1:ℝ)) (𝓝 (1/2)) := by
    have he : f 1 = 1/2 := by norm_num [f]
    rw [← he]
    exact continuous_f.continuousWithinAt
  apply h.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    self_mem_nhdsWithin] with d hd hu
  exact (full (le_of_lt hd) hu).1.symm
end Sharp