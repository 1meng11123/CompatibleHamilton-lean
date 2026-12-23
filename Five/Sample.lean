import Five.Containers
import Five.Walk
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper

def sampleSize (m : ℕ) := ⌈(Real.log m)^2⌉₊

lemma log_tail (r : ℕ) {ν ε : ℝ} (hv : 0 < ν) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < sampleSize n ∧ sampleSize n ≤ n ∧
      ((n:ℝ)+1)^r * Real.exp (-2*sampleSize n*ν^2) ≤ ε := by
  obtain ⟨M,hM⟩ := logs (by norm_num : (0:ℝ) < 1) 2
  obtain ⟨L,hL⟩ := exists_nat_gt (max 2 (max (1/ε)
    (Real.exp ((2*(r:ℝ)+1)/(2*ν^2)))))
  refine ⟨max M L,?_⟩
  intro n hn
  obtain ⟨h1,hh⟩ := max_lt_iff.mp (hL.trans_le (Nat.cast_le.mpr (show L ≤ n by omega)))
  obtain ⟨h2,h3⟩ := max_lt_iff.mp hh
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 0 < Real.log n := Real.log_pos (by linarith)
  have hl := (Real.lt_log_iff_exp_lt hn').mpr h3
  rw [div_lt_iff₀ (by positivity)] at hl
  have hu := hM n (by omega)
  rw [one_mul] at hu
  refine ⟨Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr hu.le,?_⟩
  have ha : (n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha r)
    (Real.exp_pos _).le)
  have hh : ((n:ℝ)^2)^r = Real.exp ((r:ℝ)*(2*Real.log n)) := by
    rw [Real.exp_nat_mul,two_mul,Real.exp_add,Real.exp_log hn',sq]
  rw [hh,← Real.exp_add]
  apply le_trans (b:=Real.exp (-Real.log n))
  · apply Real.exp_le_exp.mpr
    have hz : (Real.log n)^2 ≤ sampleSize n := Nat.le_ceil _
    linarith only [mul_lt_mul_of_pos_right hl hp,
      mul_le_mul_of_nonneg_right hz (sq_nonneg ν)]
  · rw [Real.exp_neg,Real.exp_log hn',← one_div,div_le_iff₀ hn']
    linarith only [(div_lt_iff₀ he).mp h2]

/-- Lemma 4.3. For every positive error, the fraction of the uniform
sample space with an independent set larger than (h+ν)m is at most that error. -/
theorem sample {h ν q : ℝ} (_hh : 0 < h) (_hu : h < 1) (hv : 0 < ν) (hq : 0 < q)
    (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V), N ≤ Fintype.card V →
      (∀ U : Finset V, h*Fintype.card V ≤ U.card →
        q*(Fintype.card V:ℝ)^2 ≤ ordered G U U / 2) →
      let m := sampleSize (Fintype.card V)
      0 < (samples V m).card ∧
      ((badSamples G m (h+ν)).card:ℝ)/(samples V m).card ≤ ε := by
  obtain ⟨r,hr⟩ := exists_nat_gt (1/q)
  rw [div_lt_iff₀ hq] at hr
  obtain ⟨N,hN⟩ := log_tail r hv he
  refine ⟨N,?_⟩
  intro V inst G hn hd
  obtain ⟨hm,hu,h⟩ := hN _ hn
  have hp : 0 < (samples V (sampleSize (Fintype.card V))).card := by
    rw [samples,card_powersetCard,card_univ]
    exact Nat.choose_pos hu
  exact ⟨hp,(div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr
    ((sample_bound hm hu hv hq hd r hr).trans
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))⟩
end Sharp.Paper
