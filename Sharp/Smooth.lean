import Sharp.Trim
import Sharp.Sampling
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S : Finset V} {t b : ℝ}

structure Level (F : System G) (S : Finset V) (t c : ℝ) extends PartialQ F where
  mass : ∀ v, ∑ u, ∑ w, q v u w = c * (if v ∈ S then 2 else 0)
  cap : ∀ v u w, q v u w ≤ 4/t^2
  onS : ∀ v u w, q v u w ≠ 0 → v ∈ S ∧ u ∈ S ∧ w ∈ S

def emptyLevel (F : System G) (S : Finset V) (t : ℝ) : Level F S t 0 where
  q := fun _ _ _ => 0
  nn := by simp
  symm := by simp
  supp := by simp
  bound := by simp
  agree := by simp
  mass := by simp
  cap := by intros; positivity
  onS := by simp

theorem level_step {c a : ℝ} (R : Level F S t c) (a0 : 0 ≤ a)
    (ha : a ≤ 2/t^2) (hc : c+a ≤ 1) (ht : 0 < t) (hb : BoundedAt F b)
    (hs : StableFractional G S b t) : Nonempty (Level F S t (c+a)) := by
  let Q := R.toPartialQ
  obtain ⟨T⟩ := hs (Q.trim t) (Q.trim_le t) (Q.trim_loss t ht)
    (Q.ban t) (Q.ban_bound t ht hb)
  let e := extend S T.q
  let q (v u w : V) := Q.q v u w + a * e v u w
  have he (v u w : V) : q v u w ≠ 0 → Q.q v u w ≠ 0 ∨ e v u w ≠ 0 := by
    intro h
    by_contra! h'
    exact h (by simp [q,h'.1,h'.2])
  have hm (v : V) : ∑ u, ∑ w, q v u w = (c+a)*(if v ∈ S then 2 else 0) := by
    have hq : ∑ u, ∑ w, Q.q v u w = _ := R.mass v
    simp only [q,e,sum_add_distrib,← mul_sum,hq,extend_mass]
    ring
  refine ⟨⟨⟨q,?_,?_,?_,?_,?_⟩,hm,?_,?_⟩⟩
  · intro v u w
    exact add_nonneg (Q.nn _ _ _) (mul_nonneg a0 (extend_bounds T v u w).1)
  · intro v u w
    unfold q e
    rw [Q.symm v u w,extend_symm T v u w]
  · intro v u w h
    rcases he _ _ _ h with h1|h1
    · exact Q.supp _ _ _ h1
    · exact (Q.usable t T h1).1
  · intro v
    rw [hm]; split <;> linarith
  · intro v u
    simp only [q,e,sum_add_distrib,← mul_sum,Q.agree v u,extend_agree T v u]
  · intro v u w
    by_cases h : e v u w = 0
    · simp only [q,h,mul_zero,add_zero]; exact R.cap _ _ _
    have h1 := (Q.usable t T h).2
    have h2 : e v u w ≤ 1 := (extend_bounds T v u w).2.trans (by split <;> norm_num)
    change Q.q v u w + a*e v u w ≤ 4/t^2
    rw [show (4:ℝ)/t^2 = 2/t^2+2/t^2 by ring]
    exact add_le_add h1 ((mul_le_of_le_one_right a0 h2).trans ha)
  · intro v u w h
    rcases he _ _ _ h with h1|h1
    · exact R.onS _ _ _ h1
    unfold e extend at h1
    split_ifs at h1 <;> first | contradiction | exact ⟨by assumption,by assumption,by assumption⟩

theorem smooth (ht : 0 < t) (hb : BoundedAt F b) (hs : StableFractional G S b t) :
    Nonempty (Level F S t 1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (t^2)
  have hp : (0:ℝ) < m := lt_trans (by positivity) hm
  have ha : 1/(m:ℝ) ≤ 2/t^2 := by
    rw [div_le_div_iff₀ hp (by positivity)]
    linarith
  have aux (j : ℕ) (hj : j ≤ m) : Nonempty (Level F S t (j/(m:ℝ))) := by
    induction j with
    | zero => simpa using (show Nonempty (Level F S t 0) from ⟨emptyLevel _ _ _⟩)
    | succ j ih =>
      obtain ⟨R⟩ := ih (by omega)
      rw [Nat.cast_succ,add_div]
      apply level_step R (by positivity) ha _ ht hb hs
      rw [← add_div,div_le_one hp]
      exact_mod_cast hj
  simpa [hp.ne'] using aux m le_rfl

theorem spread_of_stability {δ : ℝ} (hδ : 0 ≤ δ) (ht : 0 < t)
    (hb : BoundedAt F b) (hs : StableFractional G S b t) :
    Spread F S δ (4/t^2) := by
  obtain ⟨R⟩ := smooth ht hb hs
  refine ⟨R.toPartialQ,?_,R.cap,R.onS⟩
  have hv (v : V) : R.toPartialQ.a v = if v ∈ S then 1 else 0 := by
    unfold PartialQ.a PartialQ.x
    rw [R.mass]; split <;> norm_num
  unfold PartialQ.Z
  simp only [hv,sum_boole,filter_mem_eq_inter,univ_inter]
  nlinarith [mul_nonneg hδ (Nat.cast_nonneg (α:=ℝ) S.card)]

theorem log_cutoff {η : ℝ} (he : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < η*n ∧ 4/(η*n)^2 ≤ spreadCap n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (max 1 (1/η)))
  refine ⟨N,?_⟩
  intro n hn
  have hn' := hN.trans_le (Nat.cast_le.mpr hn)
  have hp := (Real.exp_pos _).trans hn'
  obtain ⟨h1,h2⟩ := max_le_iff.mp ((Real.le_log_iff_exp_le hp).mpr hn'.le)
  have h3 : 1/η ≤ (Real.log n)^2 := by nlinarith
  have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ 1/η) h3 2
  refine ⟨mul_pos he hp,?_⟩
  unfold spreadCap
  rw [show (4:ℝ)/(η*n)^2 = 4*(1/η)^2/(n:ℝ)^2 by ring]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← pow_mul] at h4
  exact mul_le_mul_of_nonneg_left h4 (by norm_num)
end Sharp