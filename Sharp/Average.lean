import Sharp.Induced
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}

/-- Only the successful samples are included. a scales the sampling probability
by n/m. No independence between membership events is used. -/
structure Samples (S : Finset V) (δ D : ℝ) where
  I : Type
  [inst : Fintype I]
  T : I → Finset V
  sub : ∀ i, T i ⊆ S
  a : I → ℝ
  pos : ∀ i, 0 ≤ a i
  one : ∀ v, (∑ i, if v ∈ T i then a i else 0) ≤ 1
  three : ∀ v u w, v ≠ u → v ≠ w → u ≠ w →
    (∑ i, if v ∈ T i ∧ u ∈ T i ∧ w ∈ T i then a i else 0) ≤ D
  many : (1-δ)*S.card ≤ ∑ i, a i * (T i).card

attribute [instance] Samples.inst

def Spread (F : System G) (S : Finset V) (δ D : ℝ) :=
  ∃ Q : PartialQ F, (1-δ)*S.card ≤ Q.Z ∧
    (∀ v u w, Q.q v u w ≤ D) ∧
    (∀ v u w, Q.q v u w ≠ 0 → v ∈ S ∧ u ∈ S ∧ w ∈ S)

variable {S : Finset V} {δ D : ℝ} (B : Samples S δ D)

theorem average (hD : 0 ≤ D)
    (h : ∀ i, Nonempty (Transitions (restrictF F (B.T i)))) : Spread F S δ D := by
  let Q := fun i => (h i).some
  let e := fun i => extend (B.T i) (Q i).q
  let q := fun v u w => ∑ i, B.a i * e i v u w
  have hq (v u w : V) (hn : q v u w ≠ 0) :
      ∃ i, e i v u w ≠ 0 := by
    by_contra! he
    exact hn (by simp [q,he])
  have support (v u w : V) (hn : q v u w ≠ 0) :
      G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w := by
    obtain ⟨i,hi⟩ := hq v u w hn
    exact extend_supp (Q i) hi
  have hm (v u : V) : ∑ w, q v u w = ∑ i, B.a i * ∑ w, e i v u w := by
    unfold q
    rw [sum_comm]
    simp only [mul_sum]
  have ht (v : V) : ∑ u, ∑ w, q v u w =
      (∑ i, if v ∈ B.T i then B.a i else 0) * 2 := by
    simp only [hm]
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    unfold e
    rw [extend_mass]
    split <;> ring
  let R : PartialQ F := {
    q := q
    nn := fun v u w => sum_nonneg (fun i _ =>
      mul_nonneg (B.pos i) (extend_bounds (Q i) v u w).1)
    symm := fun v u w => sum_congr rfl fun i _ => congrArg (B.a i * ·) (extend_symm (Q i) v u w)
    supp := support
    bound := fun v => by rw [ht]; linarith [B.one v]
    agree := fun v u => by
      rw [hm,hm]
      exact sum_congr rfl fun i _ => congrArg (B.a i * ·) (extend_agree (Q i) v u)
  }
  refine ⟨R,?_,?_,?_⟩
  · apply B.many.trans
    have ha (v : V) : R.a v = ∑ i, if v ∈ B.T i then B.a i else 0 := by
      change (∑ u, ∑ w, q v u w)/2 = _
      rw [ht]; ring
    unfold PartialQ.Z
    simp_rw [ha]
    rw [sum_comm (f:=fun v i => if v ∈ B.T i then B.a i else 0)]
    apply sum_le_sum
    intro i _
    rw [← sum_filter,sum_const,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,mul_comm]
  · intro v u w
    change q v u w ≤ D
    by_cases hn : q v u w = 0
    · rwa [hn]
    obtain ⟨hv,hw,hne,_⟩ := support _ _ _ hn
    apply le_trans _ (B.three v u w hv.ne hw.ne hne)
    apply sum_le_sum
    intro i _
    apply le_trans (mul_le_mul_of_nonneg_left (extend_bounds (Q i) v u w).2 (B.pos i))
    split <;> simp
  · intro v u w hn
    obtain ⟨i,hi⟩ := hq v u w hn
    have ht' : v ∈ B.T i ∧ u ∈ B.T i ∧ w ∈ B.T i := by
      unfold e extend at hi
      split_ifs at hi <;> first | contradiction | exact ⟨by assumption,by assumption,by assumption⟩
    exact ⟨B.sub i ht'.1,B.sub i ht'.2.1,B.sub i ht'.2.2⟩
end Sharp