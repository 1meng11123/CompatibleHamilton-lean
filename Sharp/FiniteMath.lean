import Sharp.FiniteUpper
namespace Sharp
open Finset
open scoped Classical
noncomputable section

lemma dense_from_degree {V : Type} [Fintype V] {G : Graph V} {D : ℕ}
    (hn : (0:ℝ) < Fintype.card V) (hd : ∀ v, D ≤ (nb G v).card) :
    Dense G (D/(Fintype.card V:ℝ)) := by
  intro x
  rw [div_mul_cancel₀ _ hn.ne']
  exact Nat.cast_le.mpr (hd x)

theorem finite_base {k r ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 3)
    (hr : 2 ≤ r) (hlo : 3*k+ℓ ≤ 2*(k+r)) (hu : 9*(k+r) ≤ 5*(3*k+ℓ)) :
    Guarantee (3*k+ℓ) (k+r) (r-2) := by
  intro V inst hn G hd F hb
  have hn' : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hd' := dense_from_degree hn' hd
  have hhalf : 1/2 ≤ ((k+r:ℕ):ℝ)/Fintype.card V := by
    rw [le_div_iff₀ hn',hn]; push_cast
    have : (3:ℝ)*k+ℓ ≤ 2*(k+r:ℝ) := by exact_mod_cast hlo
    linarith
  have hhigh : ((k+r:ℕ):ℝ)/Fintype.card V ≤ 5/9 := by
    rw [div_le_iff₀ hn',hn]; push_cast
    have : (9:ℝ)*(k+r:ℝ) ≤ 5*(3*k+ℓ:ℝ) := by exact_mod_cast hu
    linarith
  apply fractional_finite hd' hhalf (by linarith) hn' hb
  rw [f,if_pos hhigh,sub_mul,div_mul_cancel₀ _ hn'.ne',hn,Nat.cast_sub hr]
  push_cast
  have : (ℓ:ℝ) ≤ 3 := by exact_mod_cast hℓ'
  linarith

lemma case_small {k r t p : ℝ} (hr : 0 < r) (h3 : 3*r ≤ 2*k+1)
    (ht : 0 ≤ t) (ht' : t ≤ k) (hp : 0 ≤ p) (hpt : p+t ≤ 3*k+1)
    (hc : p*(k+r-t) ≤ (2*p-2*t-1)*r) : t = k ∧ p = 2*k+1 := by
  have h : 0 < r-(k-t) := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp hn, mul_nonneg hr.le ht]
  have h1 := mul_le_mul_of_nonneg_left (show p ≤ 3*k+1-t by linarith) h.le
  have h2 := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr h3)
  have he : t = k := by nlinarith [sq_nonneg (k-t)]
  refine ⟨he,?_⟩
  apply mul_right_cancel₀ hr.ne'
  exact le_antisymm (mul_le_mul_of_nonneg_right (by linarith) hr.le)
    (by rw [he] at hc; linarith)

lemma case_large {k r t w : ℝ} (hd : 3*k+1 ≤ 2*(k+r))
    (ht : k < t) (hw : w ≤ 3*k+1-(k+r))
    (hc : w*(k+r-t) ≤ (w+(3*k+1)-3*t-1)*r) : False := by
  have h : w < 3*r := by linarith
  linarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr h)]

theorem dirac_exact (m : ℕ) (hm : 1 ≤ m) : ExactStar (6*m) (3*m) (m-1) := by
  let k := 2*m-1
  have e1 : 6*m = 3*k+3 := by unfold k;omega
  have e2 : 3*m = k+(m+1) := by unfold k;omega
  rw [e1,e2]
  constructor
  · exact finite_base (r:=m+1) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have h := Blocks.finite_upper (k:=k) (r:=m+1) (ℓ:=3)
      (by omega) (by omega) (by omega) (by omega)
    rw [if_neg (by omega),show m+1-1=m-1+1 by omega] at h
    exact h

theorem dirac_bad (m : ℕ) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V), Fintype.card V = 6*m ∧
      ∃ G : Graph V, Dense G (1/2) ∧ ∃ F : System G, BoundedAt F m ∧ ¬ Hamilton F := by
  have h := (dirac_exact m hm).2
  rw [show m-1+1=m by omega] at h
  unfold Guarantee at h
  push Not at h
  obtain ⟨V,inst,hn,G,hd,F,hb,hh⟩ := h
  refine ⟨V,inst,hn,G,?_,F,hb,fun h' => hh.false h'.transitions.some⟩
  intro v
  rw [hn]
  have he := Nat.cast_le (α:=ℝ) |>.mpr (hd v)
  push_cast at *
  linarith
end
end Sharp