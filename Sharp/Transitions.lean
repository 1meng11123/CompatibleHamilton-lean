import Sharp.Dual

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}

/-- Eq. (trans), summing over ordered pairs, so every unordered pair occurs twice. -/
structure Transitions (F : System G) where
  q : V → V → V → ℝ
  nonneg : ∀ v u w, 0 ≤ q v u w
  symm : ∀ v u w, q v u w = q v w u
  support : ∀ v u w, q v u w ≠ 0 → G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w
  total : ∀ v, ∑ u, ∑ w, q v u w = 2
  agree : ∀ v u, ∑ w, q v u w = ∑ w, q u v w

private def atom (x y : V) : ℝ := if x = y then 1 else 0
private def useAt (p : Clone V → V) (v u : V) : ℝ :=
  atom u (p (v,false)) + atom u (p (v,true))

private def pairAt (p : Clone V → V) (v u w : V) : ℝ :=
  atom u (p (v,false)) * atom w (p (v,true)) +
  atom u (p (v,true)) * atom w (p (v,false))

private lemma pair_sum (p : Clone V → V) (v u : V) :
    ∑ w, pairAt p v u w = useAt p v u := by
  simp only [pairAt,sum_add_distrib,← mul_sum,useAt]
  simp [atom]

private lemma flow_eq (p : Clone V → V) (v u : V) :
    imbalance p (v,u) = useAt p v u - useAt p u v := by
  have hh (x y : V) : unitFlow x y (v,u) =
      (if v = x then atom u y else 0) - (if u = x then atom v y else 0) := by
    simp only [unitFlow,Prod.mk.injEq,atom]
    by_cases hv : v = x <;> by_cases hu : u = x <;> simp [hv,hu]
  simp [imbalance,Finset.sum_apply,Fintype.sum_prod_type,hh,
    sum_add_distrib,sum_sub_distrib,useAt]
  ring

omit [Fintype V] in
private lemma pair_support {p : Clone V → V} (hp : valid F p) (v u w : V)
    (h : pairAt p v u w ≠ 0) : G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w := by
  have e : u = p (v,false) ∧ w = p (v,true) ∨ u = p (v,true) ∧ w = p (v,false) := by
    by_contra hn
    unfold pairAt atom at h
    split_ifs at h <;> simp_all
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hp.1 (v,false),hp.1 (v,true),hp.2 v⟩
  · exact ⟨hp.1 (v,true),hp.1 (v,false),(hp.2 v).1.symm,fun h' => (hp.2 v).2 (F.symm h')⟩

theorem transitions (h : Balanced F) : Nonempty (Transitions F) := by
  obtain ⟨ι,inst,a,z,ha,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp h
  choose p hp heq using hz
  let Q := fun v u w => ∑ i, a i * pairAt (p i) v u w
  have sumQ (v u : V) : ∑ w, Q v u w = ∑ i, a i * useAt (p i) v u := by
    unfold Q
    rw [sum_comm]
    simp only [← mul_sum,pair_sum]
  refine ⟨⟨Q,?_,?_,?_,?_,?_⟩⟩
  · intro v u w
    apply sum_nonneg
    intro i _
    apply mul_nonneg (ha i)
    unfold pairAt atom
    split_ifs <;> norm_num
  · intro v u w
    apply sum_congr rfl
    intro i _
    unfold pairAt
    ring
  · intro v u w hn
    by_contra hbad
    apply hn
    apply sum_eq_zero
    intro i _
    have hz : pairAt (p i) v u w = 0 := by
      by_contra hu
      exact hbad (pair_support (hp i) v u w hu)
    rw [hz,mul_zero]
  · intro v
    simp only [sumQ]
    rw [sum_comm]
    have huse (i : ι) : ∑ u, useAt (p i) v u = 2 := by
      simp [useAt,atom,sum_add_distrib]; norm_num
    simp only [← mul_sum,huse,← sum_mul,hs,one_mul]
  · intro v u
    have hx := congrFun he (v,u)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,← heq,flow_eq,
      mul_sub,sum_sub_distrib] at hx
    rw [sumQ,sumQ]
    exact sub_eq_zero.mp hx

end Sharp