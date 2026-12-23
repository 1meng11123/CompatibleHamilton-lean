import Sharp.Opt

namespace Sharp
/-- The two degree counts in lines 428–461, in proportions. -/
structure Deficit (d l : ℝ) where
  p : ℝ
  r : ℝ
  t : ℝ
  a : ℝ
  t0 : 0 ≤ t
  a0 : 0 ≤ a
  ar : a ≤ r
  rp : r ≤ p
  pt : p+t ≤ 1
  imb : 2*t < a+r
  small : p*(d-t) < 2*l*(p-t)
  large : r*(d-t) < l*(r+1-3*t)
  deg : 0 < a → r ≤ 1-d

namespace Deficit
variable {d l : ℝ} (s : Deficit d l)

lemma rp_pos : 0 < s.r ∧ 0 < s.p := by
  constructor <;> linarith [s.imb,s.ar,s.rp,s.t0]

theorem small_case (hl : 0 ≤ l) (ht : s.t ≤ 1/3) : g d s.t < l := by
  rw [g,div_lt_iff₀ (by linarith)]
  have h := mul_lt_mul_of_pos_right s.small (show 0 < 1-s.t by linarith)
  have he := mul_nonneg (mul_nonneg hl s.t0) (sub_nonneg.mpr s.pt)
  apply lt_of_mul_lt_mul_left _ s.rp_pos.2.le
  linarith only [h,he]

theorem large_aux (hl : 0 ≤ l) (ht : 1/3 < s.t) (hdt : s.t < d) :
    (1-d)*(d-s.t) < l*(2-d-3*s.t) ∧ 0 < 2-d-3*s.t ∧ s.r ≤ 1-d := by
  have ha : 0 < s.a := by linarith [s.pt,s.imb,s.rp]
  have hr := s.deg ha
  have hp : 0 < s.r+1-3*s.t := by
    by_contra! hn
    exact (not_lt.mpr ((mul_nonpos_of_nonneg_of_nonpos hl hn).trans
      (mul_pos s.rp_pos.1 (sub_pos.mpr hdt)).le)) s.large
  refine ⟨?_,by linarith,hr⟩
  have h := mul_lt_mul_of_pos_left s.large (show 0 < 1-d by linarith [s.rp_pos.1])
  have he := mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hr))
    (show 0 ≤ 3*s.t-1 by linarith)
  apply lt_of_mul_lt_mul_left _ s.rp_pos.1.le
  linarith only [h,he]

include s in
theorem normal (hd : 1/2 ≤ d) (hl : 0 ≤ l) (hu : l ≤ f d) : False := by
  by_cases ht : s.t ≤ 1/3
  · exact (not_lt.mpr (hu.trans (minimum hd ht))) (s.small_case hl ht)
  have ha : 0 < s.a := by linarith [s.pt,s.imb,s.rp]
  have hdt : s.t < d := by linarith [s.deg ha,s.imb,s.ar]
  have hm := minimum hd (le_refl (1/3))
  rw [g_third] at hm
  obtain ⟨h,hpos,_⟩ := s.large_aux hl (by linarith) hdt
  have he := mul_nonneg (show 0 ≤ d-1/2 by linarith) (show 0 ≤ s.t-1/3 by linarith)
  linarith only [h,he,mul_le_mul_of_nonneg_right (hu.trans hm) hpos.le]

/-- A quantitative version of the uniform convergence argument. -/
theorem robust {κ ε τ : ℝ} (hd : d = 1/2-τ) (ha : s.a ≤ 1/2-κ)
    (hk : 0 < κ) (he : 0 < ε) (ht0 : 0 ≤ τ) (hτ : τ ≤ κ/4)
    (hε : τ ≤ ε) (hκε : τ ≤ κ*ε/4) (hl : 0 ≤ l) (hu : l ≤ 1/6-ε) : False := by
  by_cases ht : s.t ≤ 1/3
  · linarith [s.small_case hl ht,low_min (show d ≤ 5/9 by linarith) ht]
  have ha' : 0 < s.a := by linarith [s.pt,s.imb,s.rp]
  have hdt : s.t < 1/2-κ/4 := by linarith [s.deg ha',s.imb]
  obtain ⟨h,hpos,_⟩ := s.large_aux hl (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hu hpos.le
  have h2 := mul_le_mul_of_nonneg_left (show 3*κ/4 ≤ 2-d-3*s.t by linarith) he.le
  subst d
  nlinarith [mul_le_mul_of_nonneg_left (show s.t ≤ 1/2 by linarith) ht0,
    mul_le_mul_of_nonneg_left (show τ ≤ κ/4 by assumption) ht0,
    show τ^2 ≤ τ by nlinarith [s.a0]]
end Deficit
end Sharp