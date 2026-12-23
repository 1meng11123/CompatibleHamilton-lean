import Sharp.Witness
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {X Y A B Z : Finset V} {ζ a : ℝ}
local notation "N" => (Fintype.card V : ℝ)

structure Parts (A B : Finset V) : Prop where
  dis : Disjoint A B
  all : A ∪ B = univ

lemma Parts.flip (h : Parts A B) : Parts B A := ⟨h.dis.symm,by rw [union_comm,h.all]⟩
lemma Parts.other (h : Parts A B) : B = univ \ A := by
  rw [← h.all,union_sdiff_cancel_left h.dis]
lemma Parts.sum (h : Parts A B) : (A.card:ℝ)+B.card = N := by
  rw [← Nat.cast_add,← card_union_of_disjoint h.dis,h.all,card_univ]
lemma Parts.cases (h : Parts A B) (x : V) : x ∈ A ∨ x ∈ B :=
  mem_union.mp (h.all.symm ▸ mem_univ x)

def Side (G : Graph V) (A B Z : Finset V) (ζ : ℝ) :=
  ∀ x ∈ A, N/5 ≤ deg G.Adj B x ∧
    (x ∉ Z → (1/2-ζ)*N ≤ deg G.Adj B x)

structure Split (A B Z : Finset V) (ζ : ℝ)  : Prop extends Parts A B where
  low : (1/2-ζ)*N ≤ A.card
  high : (1/2-ζ)*N ≤ B.card
  bad : (Z.card:ℝ) ≤ ζ*N

lemma Split.flip (h : Split A B Z ζ) : Split B A Z ζ :=
  ⟨h.toParts.flip,h.high,h.low,h.bad⟩
lemma Split.upper (h : Split A B Z ζ) : (A.card:ℝ) ≤ (1/2+ζ)*N := by
  linarith [h.high,h.toParts.sum]

def Weak (G : Graph V) (A X : Finset V) (ζ : ℝ) :=
  A.filter fun x => deg G.Adj X x < (1/2-ζ/2)*N

lemma few (hn : 0 < N) (hz : 0 < ζ) (he : a = ζ^2/10000)
    (hu : (X.card:ℝ) ≤ (1/2+4*a)*N)
    (hl : A.card*(N/2) - 40*a*N^2 ≤ count G.Adj A X) :
    ((Weak G A X ζ).card:ℝ) ≤ ζ*N/4 := by
  let W := Weak G A X ζ
  have hw : W ⊆ A := filter_subset _ _
  have hh : count G.Adj W X ≤ W.card*((1/2-ζ/2)*N) :=
    cap fun _ h => le_of_lt (mem_filter.mp h).2
  have hr : count G.Adj (A \ W) X ≤ ((A \ W).card:ℝ)*(N/2) + N*(4*a*N) := by
    have hi : count G.Adj (A \ W) X ≤ ((A \ W).card:ℝ)*((1/2+4*a)*N) :=
      total.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    linarith only [hi,mul_le_mul_of_nonneg_right (cfull (A \ W))
      (by rw [he];positivity : 0 ≤ a*N)]
  rw [splitL hw] at hl
  rw [csub hw] at hr
  change (W.card:ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (mul_pos hz hn)
  rw [he] at hl hr
  linarith only [hh,hr,hl,sq_nonneg (ζ*N)]

def Strong (G : Graph V) (P X Z : Finset V) (ζ : ℝ) :=
  ∀ z ∈ P, N/4 ≤ deg G.Adj X z ∧ (z ∉ Z → (1/2-ζ/2)*N ≤ deg G.Adj X z)

lemma improve (hd : Dense G (1/2)) (hz : 0 < ζ) (hz' : ζ < 1/1000)
    (hp : Parts A B) (hq : Parts X Y)
    (ha : (1/2-ζ/4)*N ≤ A.card) (hb : (1/2-ζ/4)*N ≤ B.card)
    (h1 : ((Weak G A X ζ).card:ℝ) ≤ ζ*N/4)
    (h2 : ((Weak G B Y ζ).card:ℝ) ≤ ζ*N/4) :
    ∃ P Q Z, Split P Q Z ζ ∧ (Z.card:ℝ) ≤ ζ*N/2 ∧ A ⊆ P ∪ Z ∧ B ⊆ Q ∪ Z ∧
      Strong G P X Z ζ ∧ Strong G Q Y Z ζ := by
  let Z := Weak G A X ζ ∪ Weak G B Y ζ
  let P := univ.filter fun z => (z ∈ A ∧ z ∉ Z) ∨ (z ∈ Z ∧ N/4 ≤ deg G.Adj X z)
  let Q := univ \ P
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have hz0 := mul_nonneg hz.le hn
  have hl : N/4 ≤ (1/2-ζ/2)*N := by linarith [mul_le_mul_of_nonneg_right hz'.le hn]
  have hZ : (Z.card:ℝ) ≤ ζ*N/2 := by unfold Z;linarith [cunion (Weak G A X ζ) (Weak G B Y ζ)]
  have hP : A ⊆ P ∪ Z := by
    intro z h
    by_cases he : z ∈ Z
    · exact mem_union_right _ he
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,.inl ⟨h,he⟩⟩)
  have hQ : B ⊆ Q ∪ Z := by
    intro z h
    by_cases he : z ∈ Z
    · exact mem_union_right _ he
    apply mem_union_left
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,fun hp' => ?_⟩
    rcases (mem_filter.mp hp').2 with hh|hh
    · exact disjoint_left.mp hp.dis hh.1 h
    · exact he hh.1
  refine ⟨P,Q,Z,⟨⟨disjoint_sdiff_self_right,union_sdiff_of_subset (subset_univ _)⟩,?_,?_,by linarith⟩,
    hZ,hP,hQ,?_,?_⟩
  · linarith only [ha,hZ,hz0,(castle hP).trans (cunion _ _)]
  · linarith only [hb,hZ,hz0,(castle hQ).trans (cunion _ _)]
  · intro z hz
    rcases (mem_filter.mp hz).2 with ⟨h,e⟩|⟨h,e⟩
    · have hi : (1/2-ζ/2)*N ≤ deg G.Adj X z := le_of_not_gt
        (fun he => e (mem_union_left _ (mem_filter.mpr ⟨h,he⟩)))
      exact ⟨hl.trans hi,fun _ => hi⟩
    · exact ⟨e,fun h' => (h' h).elim⟩
  · intro z h
    have he := (mem_sdiff.mp h).2
    by_cases hZ : z ∈ Z
    · have hg : deg G.Adj X z < N/4 := lt_of_not_ge fun h =>
        he (mem_filter.mpr ⟨mem_univ _,.inr ⟨hZ,h⟩⟩)
      have hh := split_degree hd X z
      rw [← hq.other] at hh
      exact ⟨by linarith,fun h => (h hZ).elim⟩
    · have hB := (hp.cases z).resolve_left fun h =>
        he (mem_filter.mpr ⟨mem_univ _,.inl ⟨h,hZ⟩⟩)
      have hi : (1/2-ζ/2)*N ≤ deg G.Adj Y z := le_of_not_gt
        (fun he => hZ (mem_union_right _ (mem_filter.mpr ⟨hB,he⟩)))
      exact ⟨hl.trans hi,fun _ => hi⟩

lemma Strong.move (h : Strong G A X Z ζ) (hz : ζ < 1/1000)
    (hZ : (Z.card:ℝ) ≤ ζ*N/2) (hx : X ⊆ Y ∪ Z) : Side G A Y Z ζ := by
  intro z h'
  have he := adjust (G:=G) z hx
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  exact ⟨by linarith [(h z h').1,mul_le_mul_of_nonneg_right hz.le hn],
    fun hZ' => by linarith [(h z h').2 hZ']⟩
end Sharp.Link