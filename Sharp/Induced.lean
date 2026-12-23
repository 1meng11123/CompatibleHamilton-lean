import Sharp.Walk
import Sharp.Density
import Sharp.Fractional

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}

def restrictG (G : Graph V) (T : Finset V) : Graph T where
  Adj x y := G.Adj x.val y.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

def restrictF (F : System G) (T : Finset V) : System (restrictG G T) where
  bad x u w := F.bad x.val u.val w.val
  symm := fun h => F.symm h
  valid := fun h => ⟨(F.valid h).1,(F.valid h).2.1,fun e => (F.valid h).2.2 (congrArg Subtype.val e)⟩

def extend (T : Finset V) (q : T → T → T → ℝ) (v u w : V) : ℝ :=
  if hv : v ∈ T then
    if hu : u ∈ T then
      if hw : w ∈ T then q ⟨v,hv⟩ ⟨u,hu⟩ ⟨w,hw⟩ else 0
    else 0
  else 0

lemma subtype_sum (T : Finset V) (p : V → ℝ) (h : ∀ x, x ∉ T → p x = 0) :
    ∑ x, p x = ∑ x : T, p x.val := by
  rw [← sum_subset (subset_univ T) (fun x _ hx => h x hx)]
  exact (sum_attach T p).symm

variable {T : Finset V} (Q : Transitions (restrictF F T))
lemma extend_x (v u : T) : ∑ w, extend T Q.q v u w = ∑ w, Q.q v u w := by
  rw [subtype_sum T _ (by intro w hw; simp [extend,hw])]
  simp [extend]

lemma extend_mass (v : V) :
    ∑ u, ∑ w, extend T Q.q v u w = if v ∈ T then 2 else 0 := by
  by_cases h : v ∈ T
  · rw [if_pos h,subtype_sum T _ (by intro u hu; simp [extend,hu])]
    exact (sum_congr rfl fun u _ => extend_x Q ⟨v,h⟩ u).trans (Q.total _)
  · simp [extend,h]

lemma extend_agree (v u : V) : ∑ w, extend T Q.q v u w = ∑ w, extend T Q.q u v w := by
  by_cases hv : v ∈ T
  · by_cases hu : u ∈ T
    · rw [extend_x Q ⟨v,hv⟩ ⟨u,hu⟩,extend_x Q ⟨u,hu⟩ ⟨v,hv⟩]
      exact Q.agree _ _
    · simp [extend,hu]
  · simp [extend,hv]

omit [Fintype V] in
lemma extend_supp {v u w : V} (h : extend T Q.q v u w ≠ 0) :
    G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w := by
  unfold extend at h
  split_ifs at h <;> try contradiction
  obtain ⟨h1,h2,h3,h4⟩ := Q.support _ _ _ h
  exact ⟨h1,h2,fun e => h3 (Subtype.ext e),h4⟩

lemma trans_le_one {W : Type} [Fintype W] {H : Graph W} {J : System H}
    (R : Transitions J) (v u w : W) : R.q v u w ≤ 1 := by
  by_cases he : R.q v u w = 0
  · simp [he]
  have hne := (R.support _ _ _ he).2.2.1
  have ht : ∑ i ∈ ({u,w} : Finset W), ∑ j, R.q v i j ≤ 2 := by
    rw [← R.total v]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
      sum_nonneg fun j _ => R.nonneg _ _ _
  rw [sum_pair hne] at ht
  have a := single_le_sum (f:=R.q v u) (fun j _ => R.nonneg v u j) (mem_univ w)
  have b := single_le_sum (f:=R.q v w) (fun j _ => R.nonneg v w j) (mem_univ u)
  linarith [R.symm v u w]

omit [Fintype V] in
lemma extend_bounds (v u w : V) :
    0 ≤ extend T Q.q v u w ∧
    extend T Q.q v u w ≤ if v ∈ T ∧ u ∈ T ∧ w ∈ T then 1 else 0 := by
  unfold extend
  split_ifs <;> first | exact ⟨Q.nonneg _ _ _,trans_le_one Q _ _ _⟩ | norm_num
  all_goals tauto

omit [Fintype V] in
lemma extend_symm (v u w : V) : extend T Q.q v u w = extend T Q.q v w u := by
  unfold extend
  split_ifs <;> first | rfl | exact Q.symm _ _ _

end Sharp