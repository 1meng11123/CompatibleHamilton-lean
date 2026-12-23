import Sharp.FiniteMath
import Sharp.Parity
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V}

theorem odd_case {k r : ℕ} (hn : Fintype.card V = 3*k+1)
    (hd : ∀ x, k+r ≤ (nb G x).card) (hm : ∀ x, (M x).card ≤ r)
    (hodd : r%2=1) (hmin : 3*k+1 ≤ 2*(k+r)) (hmax : 9*(k+r) ≤ 5*(3*k+1)) :
    Paired G M := by
  by_contra h
  obtain ⟨z,hz,hw⟩ := hall_tags h
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hd' := dense_from_degree hn' hd
  have hm' (x) : ((M x).card:ℝ) ≤ (r:ℝ)/Fintype.card V * Fintype.card V := by
    rw [div_mul_cancel₀ _ hn'.ne']; exact Nat.cast_le.mpr (hm x)
  have hw' : mass z Tag.W ≤ -1 := by
    unfold mass
    exact_mod_cast (show ∑ x, (z x).W ≤ -1 by omega)
  have h0 : 0 ≤ mass z Tag.A := sum_nonneg fun x _ => by exact_mod_cast (z x).local_bounds.1
  have h1 : mass z Tag.A ≤ mass z Tag.R :=
    sum_le_sum fun x _ => by exact_mod_cast (z x).local_bounds.2.1
  have h2 : mass z Tag.R ≤ mass z Tag.P :=
    sum_le_sum fun x _ => by exact_mod_cast (z x).local_bounds.2.2.1
  have h3 : mass z Tag.P + mass z Tag.E ≤ 3*(k:ℝ)+1 := by
    have h : ∑ x, (((z x).P:ℝ)+(z x).E) ≤ ∑ _x : V, (1:ℝ) :=
      sum_le_sum fun x _ => by exact_mod_cast (z x).local_bounds.2.2.2.1
    simpa [mass,sum_add_distrib,hn] using h
  have h4 : 0 ≤ mass z Tag.E := sum_nonneg fun x _ => by
    exact_mod_cast (z x).local_bounds.2.2.2.2.1
  by_cases ht : mass z Tag.E ≤ k
  · have hcP : mass z Tag.cP = 2*mass z Tag.P - 2*mass z Tag.E + mass z Tag.W := by
      simp [mass,Tag.cP,sum_add_distrib,sum_sub_distrib,mul_sum]
    have hs := double_count (k:=z) hd' hm' Tag.P Tag.cP
      (fun z => le_trans z.local_bounds.1 (le_trans z.local_bounds.2.1 z.local_bounds.2.2.1))
      (fun z => z.local_bounds.2.2.2.2.2.2.1)
      (fun x y e => (Tag.marks _ _ (bit_cases M x y) (bit_cases M y x) (hz x y e)).1)
    rw [div_mul_cancel₀ _ hn'.ne',div_mul_cancel₀ _ hn'.ne',Nat.cast_add] at hs
    have h3r : 3*(r:ℝ) ≤ 2*(k:ℝ)+1 := by exact_mod_cast (show 3*r ≤ 2*k+1 by omega)
    obtain ⟨he,hp⟩ := case_small hr h3r h4 ht (h0.trans (h1.trans h2)) h3
      (hs.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le))
    exact parity_contradiction hn hd hp hm hz hodd (by linarith)
  · have h5 : 2*mass z Tag.E ≤ mass z Tag.A + mass z Tag.R + mass z Tag.W := by
      unfold mass
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
      exact sum_le_sum fun x _ => by exact_mod_cast (z x).local_bounds.2.2.2.2.2.1
    have hs := sparse_rows hz hd' (by linarith)
    rw [div_mul_cancel₀ _ hn'.ne',hn] at hs
    push_cast at hs
    have hcR : mass z Tag.cR = mass z Tag.R + (3*(k:ℝ)+1) - 3*mass z Tag.E + mass z Tag.W := by
      simp [mass,Tag.cR,sum_add_distrib,sum_sub_distrib,mul_sum,hn]
    have hb := double_count (k:=z) hd' hm' Tag.R Tag.cR
      (fun z => le_trans z.local_bounds.1 z.local_bounds.2.1)
      (fun z => z.local_bounds.2.2.2.2.2.2.2)
      (fun x y e => (Tag.marks _ _ (bit_cases M x y) (bit_cases M y x) (hz x y e)).2)
    rw [div_mul_cancel₀ _ hn'.ne',div_mul_cancel₀ _ hn'.ne',Nat.cast_add] at hb
    exact case_large (by exact_mod_cast hmin) (lt_of_not_ge ht) hs
      (hb.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le))

/-- Proposition prop:finite (lines 915–957), with explicit small-order guard. -/
theorem finite_exact {k r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 3)
    (hr : 2 ≤ r) (hlo : 3*k+ℓ ≤ 2*(k+r)) (hu : 9*(k+r) ≤ 5*(3*k+ℓ)) :
    ExactStar (3*k+ℓ) (k+r) (if ℓ=1 ∧ r%2=1 then r-1 else r-2) := by
  have hx := Blocks.finite_upper (k:=k) (r:=r) hℓ hℓ' (by omega) (by omega)
  split
  · next he =>
      obtain ⟨rfl,ho⟩ := he
      constructor
      · intro W inst hn H hd F hb
        apply (criterion (b:=r-1) (G:=H) (fun v => by have := hd v; omega)).mpr _ F hb
        intro M _ hm
        exact toPerfect (odd_case hn hd (fun v => by have := hm v; omega) ho hlo hu)
      · rw [show r-1+1 = r by omega]; rwa [if_pos (by simp [ho])] at hx
  · next he =>
      exact ⟨finite_base hℓ hℓ' hr hlo hu,by rwa [if_neg he,← show r-2+1=r-1 by omega] at hx⟩

theorem finite_formula {n D k ℓ : ℕ} (hn : 12 ≤ n) (hn' : n = 3*k+ℓ)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 3) (hd : n ≤ 2*D) (hu : 9*D ≤ 5*n) :
    let r := D-k
    ExactStar n D (if ℓ=1 ∧ r%2=1 then r-1 else r-2) := by
  have h := finite_exact (k:=k) (r:=D-k) hℓ hℓ' (by omega) (by omega) (by omega)
  rwa [← hn',show k+(D-k)=D by omega] at h
end Sharp