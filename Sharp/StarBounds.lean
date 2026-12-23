import Sharp.Finite
import Sharp.Rounding
open Finset
open scoped Classical
noncomputable section
namespace Sharp

def HamiltonGuarantee (n D b : ℕ) :=
  ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ G : Graph V,
    (∀ v, D ≤ (nb G v).card) → ∀ F : System G, BoundedAt F b → Hamilton F

lemma HamiltonGuarantee.star {n D b : ℕ} (h : HamiltonGuarantee n D b) :
    Guarantee n D b := fun V _ hv G hd F hb => (h V hv G hd F hb).transitions

theorem weighted_all {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → WeightedExample n d (f d*n+24) := by
  obtain ⟨ht,ht',hdt⟩ := opt_valid hd hu
  have hp : 0 < 1-opt d-d := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (4/(1-opt d-d))
  refine ⟨max 1 N,?_⟩
  intro n hn
  rw [← opt_eq hd]
  apply weighted_explicit hd hu ht ht' hdt (by omega)
  rw [mul_comm,← div_lt_iff₀ hp]
  exact hN.trans_le (Nat.cast_le.mpr (by omega))

lemma star_cap {n r : ℕ} {d : ℝ}
    (h : WeightedExample n d (f d*n+24)) (hr : Guarantee n ⌈d*n⌉₊ r) :
    (r:ℝ) < f d*n+24 := by
  obtain ⟨V,inst,hv,G,D,c,hd,hc,hb⟩ := h
  by_contra! he
  apply hb
  apply hr V hv G _ (same G c)
  · intro x u e
    exact (same_bound hc x u e).trans (by linarith)
  intro x
  apply Nat.ceil_le.mpr
  rw [← hv]
  exact hd x

lemma star_floor {n D : ℕ} (hn : 8 ≤ n) (hD : n ≤ 2*D) (hu : D < n) :
    Guarantee n D (⌊f (D/n) * n⌋₊-1) := by
  intro V inst hv G hg F hb
  have hn' : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h : (n:ℝ) ≤ 2*D := by exact_mod_cast hD
  have hd : 1/2 ≤ (D:ℝ)/n := (le_div_iff₀ hp).mpr (by linarith)
  have hd' : (D:ℝ)/n < 1 := (div_lt_iff₀ hp).mpr (by
    rw [one_mul];exact_mod_cast hu)
  have hf : 1/8 ≤ f (D/n) := by
    unfold f;split <;> linarith [Real.sqrt_nonneg (2*(D:ℝ)/n-1),
      Real.sqrt_nonneg (2*((D:ℝ)/n)-1)]
  have ht : 1 ≤ f (D/n)*n := by linarith [mul_le_mul_of_nonneg_right hf hp.le]
  have hi : 1 ≤ ⌊f (D/n)*n⌋₊ := Nat.le_floor (by simpa using ht)
  have hv' : (0:ℝ) < Fintype.card V := by rwa [hv]
  have hden := dense_from_degree hv' hg
  rw [hv] at hden
  apply fractional_finite hden hd hd' hv' hb
  rw [hv,Nat.cast_sub hi,Nat.cast_one,sub_add_cancel]
  exact Nat.floor_le (by linarith)

lemma max_integer {P : ℕ → Prop} {k : ℕ} {u : ℝ}
    (hk : P k) (hu : ∀ i, P i → (i:ℝ) < u) : ∃ m, IsGreatest {i | P i} m := by
  let A := (range ⌈u⌉₊).filter P
  have ha (i) (hi : P i) : i ∈ A := mem_filter.mpr
    ⟨mem_range.mpr (Nat.cast_lt (α:=ℝ) |>.mp ((hu i hi).trans_le (Nat.le_ceil u))),hi⟩
  have h : A.Nonempty := ⟨k,ha k hk⟩
  exact ⟨A.max' h,(mem_filter.mp (max'_mem A h)).2,fun i hi => le_max' A i (ha i hi)⟩
end Sharp