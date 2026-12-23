import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Sharp

def f (d : ℝ) := if d ≤ 5 / 9 then d - 1 / 3 else (d + √(2*d-1)) / 4
def g (d t : ℝ) := (1-t)*(d-t)/(2*(1-2*t))
def opt (d : ℝ) := min (1/3) ((1 - √(2*d-1))/2)

theorem root_join : √(2 * (5/9 : ℝ) - 1) = 1/3 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/3)]
  norm_num

theorem continuous_f : Continuous f := by
  unfold f
  apply Continuous.if_le
  · exact continuous_id.sub continuous_const
  · exact (continuous_id.add (((continuous_const.mul continuous_id).sub
      continuous_const).sqrt)).div_const _
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    change x = 5/9 at hx
    rw [hx, root_join]
    norm_num

theorem f_half : f (1/2) = 1/6 := by norm_num [f]

theorem f_upper_range {d : ℝ} (hd : 5/9 ≤ d) : f d = (d + √(2*d-1))/4 := by
  unfold f
  split
  · have : d = 5/9 := by linarith
    rw [this, root_join]
    norm_num
  · rfl

theorem sqrt_bounds {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    √(2*d-1) < 1 ∧ √(2*d-1) < d := by
  constructor
  · rw [Real.sqrt_lt (by linarith) (by norm_num)]
    linarith
  · rw [Real.sqrt_lt (by linarith) (by linarith)]
    nlinarith [sq_pos_of_ne_zero (show d-1 ≠ 0 by linarith)]

theorem f_bounds {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    0 < f d ∧ 2 * f d < d := by
  unfold f
  split
  · constructor <;> linarith
  · constructor <;> linarith [(sqrt_bounds hd hu).2, Real.sqrt_nonneg (2*d-1)]

theorem opt_valid {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    0 < opt d ∧ opt d ≤ 1/3 ∧ d < 1 - opt d := by
  have h := (sqrt_bounds hd hu).1
  refine ⟨lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
  by_cases h' : d ≤ 5/9
  · linarith [show opt d ≤ 1/3 from min_le_left _ _]
  have hs := Real.sq_sqrt (show 0 ≤ 2*d-1 by linarith)
  have hp := Real.sqrt_pos.2 (show 0 < 2*d-1 by linarith)
  nlinarith [show opt d ≤ (1-√(2*d-1))/2 from min_le_right _ _,
    mul_pos hp (sub_pos.mpr h)]

theorem g_third (d : ℝ) : g d (1/3) = d - 1/3 := by unfold g; ring

theorem opt_eq {d : ℝ} (_hd : 1/2 ≤ d) : g d (opt d) = f d := by
  by_cases h : d ≤ 5/9
  · have hr := Real.sqrt_le_sqrt (show 2*d-1 ≤ 2*(5/9)-1 by linarith)
    rw [root_join] at hr
    rw [opt, min_eq_left (by linarith), g_third, f, if_pos h]
  · have hr := Real.sqrt_le_sqrt (show 2*(5/9)-1 ≤ 2*d-1 by linarith)
    rw [root_join] at hr
    rw [opt, min_eq_right (by linarith), f, if_neg h, g, div_eq_iff (by linarith)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*d-1 by linarith)]

theorem low_min {d t : ℝ} (hd : d ≤ 5/9) (ht : t ≤ 1/3) :
    d - 1/3 ≤ g d t := by
  rw [g, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 1/3-t by linarith) (show 0 ≤ 2-3*d-t by linarith)]

/-- main.tex 264–277. The two certificates are a product and a square. -/
theorem minimum {d t : ℝ} (_hd : 1/2 ≤ d) (ht : t ≤ 1/3) : f d ≤ g d t := by
  unfold f
  split
  · exact low_min (by assumption) ht
  · rw [g, le_div_iff₀ (by linarith)]
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*d-1 by linarith),
      sq_nonneg (t - (1-√(2*d-1))/2)]

end Sharp