import Sharp.Opt
import Sharp.StrongBlock

noncomputable section
namespace Sharp

/-- Direct estimate avoiding any unquantified asymptotic notation. -/
private theorem estimate {n a r m q L d t : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (ht' : t ≤ 1/3) (hd : d < 1)
    (ha : a ≤ t*n+1) (hr : r ≤ (d-t)*n+2) (hr0 : 0 ≤ r)
    (hm : (1-2*t)*n-1 ≤ m) (hq : q*m ≤ a*r) (hq0 : 0 ≤ q)
    (hq' : q ≤ n+2) (hl : 2*L ≤ q+r+6) : L ≤ g d t*n+24 := by
  have hp : 0 < 1-2*t := by linarith
  have hn' : 0 < n := by linarith
  have h1 := mul_le_mul_of_nonneg_left hm hq0
  have h2 := mul_le_mul ha hr hr0 (by positivity)
  have h3 : q*(1-2*t) ≤ t*(d-t)*n+8 := by
    apply le_of_mul_le_mul_right _ hn'
    linarith only [h1,h2,hq,hq',hn,
      mul_le_mul_of_nonneg_right ht' hn'.le,mul_lt_mul_of_pos_right hd hn']
  have h4 := mul_le_mul_of_nonneg_right hr hp.le
  have h5 := mul_le_mul_of_nonneg_right hl hp.le
  have hg : g d t * (2*(1-2*t)) = (1-t)*(d-t) :=
    div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_right _ hp
  linarith only [h3,h4,h5,ht,ht',congrArg (· * n) hg]

private theorem rounding {a b m r n : ℕ} {d t : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t) (ht' : t ≤ 1/3) (hd : d < 1)
    (ha : a = b+1) (hb : (b:ℝ) ≤ t*n) (hm : a + (b+m) = n)
    (hr : 0 < r) (hr' : r+1 < m) (hrd : (r:ℝ) ≤ (d-t)*n+2)
    (hD : d*n ≤ ((b+r:ℕ):ℝ)) : WeightedExample n d (g d t*n+24) := by
  let q := a*r/m
  let h := (r-q+1)/2
  have ham : a ≤ m+2 := by
    have h3 : 3*b ≤ n := by
      have : 3*(b:ℝ) ≤ n := by nlinarith [mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg n)]
      exact_mod_cast this
    omega
  have hp : 0 < m := by omega
  have hq : q*m ≤ a*r := Nat.div_mul_le_self _ _
  have hu : q ≤ r+2 := by
    apply le_of_mul_le_mul_right _ hp
    nlinarith [Nat.mul_le_mul_right r ham]
  have hh : 2*h < m := by
    have htaux (x y : ℕ) : 2*((x-y+1)/2) ≤ x+1 := by omega
    exact (htaux r q).trans_lt hr'
  have hf : r ≤ q + 2*h := by unfold h; omega
  refine Blocks.weighted_parameters hm ha hr (by omega) hh hf hD ?_
  have hl : 2*(q+1+h) ≤ q+r+6 := by unfold h; omega
  apply estimate (a:=(a:ℝ)) (m:=(m:ℝ)) (r:=(r:ℝ)) (q:=(q:ℝ))
    (by exact_mod_cast hn) ht ht' hd _ hrd (by positivity) _ (by exact_mod_cast hq)
    (by positivity) _ (by exact_mod_cast hl)
  · rw [ha,Nat.cast_add,Nat.cast_one]; linarith
  · have he : (a:ℝ)+(b+m:ℝ) = n := by exact_mod_cast hm
    have he' : (a:ℝ) = b+1 := by exact_mod_cast ha
    linarith
  · exact_mod_cast (show q ≤ n+2 by omega)

/-- Proposition prop:construction, main.tex 279–308. Uniform additive constant 24. -/
theorem weighted_explicit {d t : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) (ht : 0 < t)
    (ht' : t ≤ 1/3) (_hdt : d < 1-t) {n : ℕ} (hn : 1 ≤ n)
    (hgap : 4 < (1-t-d)*n) : WeightedExample n d (g d t*n+24) := by
  let b := ⌊t*n⌋₊
  let D := ⌈d*n⌉₊
  let r := D-b
  let m := n-2*b-1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb : (b:ℝ) ≤ t*n := Nat.floor_le (by positivity)
  have hb' : t*n < b+1 := Nat.lt_floor_add_one _
  have hD : d*n ≤ (D:ℝ) := Nat.le_ceil _
  have hd0 : 0 ≤ d := by linarith
  have hD' : (D:ℝ) < d*n+1 := Nat.ceil_lt_add_one (by positivity)
  have hbd : b < D := by
    have : (b:ℝ) < D := by nlinarith [mul_pos (show 0 < d-t by linarith) (show (0:ℝ) < n by linarith)]
    exact_mod_cast this
  have hdb : D+b+2 < n := by
    have : (D:ℝ)+b+2 < n := by linarith
    exact_mod_cast this
  have he : b+r = D := by unfold r; omega
  apply rounding (a:=b+1) (b:=b) (m:=m) (r:=r) hn ht ht' hu rfl hb
    (by unfold m; omega) (by omega) (by unfold m; omega)
  · have : (b:ℝ)+r = D := by exact_mod_cast he
    linarith
  · rwa [he]

theorem construction_explicit {d t : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) (ht : 0 < t)
    (ht' : t ≤ 1/3) (_hdt : d < 1-t) {n : ℕ} (hn : 1 ≤ n)
    (hgap : 4 < (1-t-d)*n) : ExampleAt n d (g d t*n+24) := by
  exact (weighted_explicit hd hu ht ht' _hdt hn hgap).integral

theorem construction {d t : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) (ht : 0 < t)
    (ht' : t ≤ 1/3) (hdt : d < 1-t) : Obstructions d (g d t) := by
  have hp : 0 < 1-t-d := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / (1-t-d))
  refine ⟨24,by norm_num,max 1 N,?_⟩
  intro n hn
  apply construction_explicit hd hu ht ht' hdt ((le_max_left _ _).trans hn)
  rw [mul_comm,← div_lt_iff₀ hp]
  exact hN.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))

theorem extremal {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) : Obstructions d (f d) := by
  obtain ⟨ht,ht',hdt⟩ := opt_valid hd hu
  rw [← opt_eq hd]
  exact construction hd hu ht ht' hdt
end Sharp