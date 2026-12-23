import Sharp.StarBounds
noncomputable section
namespace Sharp

def Window (d ε : ℝ) (n : ℕ) :=
  let D := ⌈d*n⌉₊
  ∃ b c : ℕ, IsGreatest {i | HamiltonGuarantee n D i} b ∧
    IsGreatest {i | Guarantee n D i} c ∧
    (f d-ε)*n ≤ b ∧ b ≤ c ∧ (c:ℝ) ≤ f d*n+24 ∧ ⌊f (D/n)*n⌋₊-1 ≤ c

lemma integral_window {d ε l : ℝ} (hd : 1/2 ≤ d) (hu : d < 1)
    (hl : 0 ≤ l) (he : f d-ε < l) (hw : Wins d l) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Window d ε n := by
  obtain ⟨M,hM⟩ := hw
  obtain ⟨K,hK⟩ := weighted_all hd hu
  obtain ⟨P,hP⟩ := exists_nat_gt (1/(l-(f d-ε)))
  obtain ⟨Q,hQ⟩ := exists_nat_gt (1/(1-d))
  rw [div_lt_iff₀ (by linarith)] at hP hQ
  refine ⟨8+M+K+P+Q,?_⟩
  intro n hn
  let D := ⌈d*n⌉₊
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have hd' : d*n ≤ (D:ℝ) := Nat.le_ceil _
  have hl' : n ≤ 2*D := by
    have : (n:ℝ) ≤ 2*D := by linarith [mul_le_mul_of_nonneg_right hd hn']
    exact_mod_cast this
  have hu' : D < n := by
    have h1 : (D:ℝ) < d*n+1 := Nat.ceil_lt_add_one
      (mul_nonneg (by linarith) hn')
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (by omega : Q ≤ n))
      (sub_nonneg.mpr hu.le)]
  have hi : HamiltonGuarantee n D ⌊l*n⌋₊ := by
    intro V inst hv G hg F hb
    apply hM V (by omega) G _ F
    · intro x y e
      rw [hv]
      exact (hb x y e).trans (Nat.floor_le (by positivity))
    intro x
    rw [hv]
    exact hd'.trans (Nat.cast_le.mpr (hg _))
  have hcap (i : ℕ) (h : Guarantee n D i) : (i:ℝ) < f d*n+24 :=
    star_cap (hK n (by omega)) h
  obtain ⟨b,hb⟩ := max_integer hi (fun i h => hcap i h.star)
  obtain ⟨c,hc⟩ := max_integer hi.star hcap
  have hhb : HamiltonGuarantee n D b := hb.1
  refine ⟨b,c,hb,hc,?_,hc.2 hhb.star,(hcap c hc.1).le,hc.2 (star_floor (by omega) hl' hu')⟩
  have h1 : (⌊l*n⌋₊:ℝ) ≤ b := Nat.cast_le.mpr (hb.2 hi)
  linarith only [h1,Nat.lt_floor_add_one (l*n),hP,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (by omega : P ≤ n))
      (sub_nonneg.mpr he.le)]
end Sharp