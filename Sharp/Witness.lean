import Sharp.Join
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {X Y A B : Finset V} {a : ℝ}

lemma deg_sub (h : A ⊆ B) (x : V) : deg G.Adj A x ≤ deg G.Adj B x :=
  castle (filter_subset_filter _ h)

lemma split_deg (h : A ⊆ B) (x : V) :
    deg G.Adj B x = deg G.Adj A x + deg G.Adj (B \ A) x := by
  simpa [count] using (splitR (r:=G.Adj) (B:={x}) h)

lemma adjust (x : V) (h : A ⊆ B ∪ X) :
    deg G.Adj A x ≤ deg G.Adj B x + X.card := by
  have he : A.filter (G.Adj x) ⊆ B.filter (G.Adj x) ∪ X := by
    intro v hv
    obtain ⟨hv,e⟩ := mem_filter.mp hv
    rcases mem_union.mp (h hv) with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨he,e⟩)
    · exact mem_union_right _ he
  exact (castle he).trans (cunion _ _)

lemma plus_count (h : A ⊆ B ∪ X) :
    count G.Adj Y A ≤ count G.Adj Y B + count G.Adj Y X := by
  unfold count
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have he : A.filter (G.Adj x) ⊆ B.filter (G.Adj x) ∪ X.filter (G.Adj x) := by
    rw [← filter_union]
    exact filter_subset_filter _ h
  exact (castle he).trans (cunion _ _)

variable [Fintype V]
local notation "N" => (Fintype.card V : ℝ)

lemma cfull (A : Finset V) : (A.card:ℝ) ≤ N := Nat.cast_le.mpr (card_le_univ _)
lemma ccompl (A : Finset V) : ((univ \ A).card:ℝ) = N-A.card := by
  rw [csub (subset_univ A),card_univ]
lemma univ_deg (hd : Dense G (1/2)) (x : V) : N/2 ≤ deg G.Adj univ x := by
  change N/2 ≤ ((nb G x).card:ℝ)
  linarith [hd x]
lemma split_degree (hd : Dense G (1/2)) (A : Finset V) (x : V) :
    N/2 ≤ deg G.Adj A x + deg G.Adj (univ \ A) x := by
  rw [← split_deg (subset_univ _)];exact univ_deg hd x

lemma outside_bound (ha : 0 < a) (hn : 0 < N)
    (hd : Dense G (1/2)) (_hx : (1/2-a)*N ≤ X.card)
    (hy : (1/2-a)*N ≤ Y.card) (h : count G.Adj X Y < a*N^2)
    (ha' : a ≤ 1/8) : (X.card:ℝ) ≤ (1/2+4*a)*N := by
  by_contra! hg
  have hl : (N/4) ≤ Y.card := by linarith [mul_le_mul_of_nonneg_right ha' hn.le]
  have he := ordered_lower hd Y X
  rw [← graph_count,count_symm] at he
  have hp : 4*a*N ≤ 1/2*N+X.card-N := by linarith
  linarith only [he,h,mul_le_mul hl hp (by positivity) (Nat.cast_nonneg _)]

lemma cut_witness (ha : 0 < a) (hn : 0 < N)
    (hd : Dense G (1/2)) (hx : (1/2-a)*N ≤ X.card)
    (hy : (1/2-a)*N ≤ Y.card) (h : count G.Adj X Y < a*N^2)
    (ha' : a ≤ 1/100) :
    count G.Adj X (univ \ X) ≤ 30*a*N^2 ∨
    (1/4-30*a)*N^2 ≤ count G.Adj X (univ \ X) := by
  let I := X ∩ Y
  have hi : count G.Adj I (X ∪ Y) ≤ 2*a*N^2 := by
    have h1 : count G.Adj I X ≤ count G.Adj Y X :=
      mono inter_subset_right (Subset.refl _) (fun _ _ _ _ e => e)
    rw [count_symm (X:=Y) (Y:=X)] at h1
    have h2 : count G.Adj I Y ≤ count G.Adj X Y :=
      mono inter_subset_left (Subset.refl _) (fun _ _ _ _ e => e)
    linarith only [h,h1,h2,plus_count (G:=G) (Y:=I) (Subset.refl (X ∪ Y))]
  have hl := ordered_lower hd I (X ∪ Y)
  rw [← graph_count] at hl
  have eq : ((X ∪ Y).card:ℝ) + I.card = X.card + (Y.card:ℝ) := by
    exact_mod_cast card_union_add_card_inter X Y
  have hs : 2*a*N ≤ N/50 := by linarith [mul_le_mul_of_nonneg_right ha' hn.le]
  have hp := mul_pos ha hn
  by_cases he : (I.card:ℝ) ≤ N/4
  · left
    have hb : N/8 ≤ 1/2*N+(X ∪ Y).card-N := by linarith only [hx,hy,eq,he,hs,hn]
    have hi' : (I.card:ℝ) ≤ 16*a*N := by
      apply le_of_mul_le_mul_right _ hn
      linarith only [hl,hi,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) I.card)]
    let Z := univ \ (X ∪ Y)
    have hz : (Z.card:ℝ) ≤ 18*a*N := by
      unfold Z;rw [ccompl];linarith only [hx,hy,eq,hi']
    have hZ : univ \ X ⊆ Y ∪ Z := by
      intro v hv;simp only [Z,mem_sdiff,mem_union] at hv ⊢;tauto
    have hu : count G.Adj X Z ≤ N*(18*a*N) :=
      total.trans (mul_le_mul (cfull X) hz (Nat.cast_nonneg _) hn.le)
    linarith only [plus_count (G:=G) (Y:=X) hZ,hu,h,mul_pos ha (sq_pos_of_pos hn)]
  · right
    have hu : ((X ∪ Y).card:ℝ) ≤ N/2+8*a*N := by
      by_contra! hg
      have hh : 8*a*N ≤ 1/2*N+(X ∪ Y).card-N := by linarith
      linarith only [hl,hi,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) I.card),
        mul_lt_mul_of_pos_right (lt_of_not_ge he) hp]
    have hz : ((X \ Y).card:ℝ) ≤ 9*a*N := by
      have heq : ((X \ Y).card:ℝ)+I.card = X.card := by
        exact_mod_cast card_sdiff_add_card_inter X Y
      linarith only [heq,eq,hu,hy]
    have hh : X ⊆ Y ∪ (X \ Y) := by intro v hv;simp [hv]
    have hi' : count G.Adj X (X \ Y) ≤ N*(9*a*N) :=
      total.trans (mul_le_mul (cfull X) hz (Nat.cast_nonneg _) hn.le)
    have hd' := row (A:=X) (fun x _ => univ_deg hd x)
    rw [splitR (subset_univ X)] at hd'
    linarith only [plus_count (G:=G) (Y:=X) hh,h,hi',hd',
      mul_le_mul_of_nonneg_right hx hn.le,mul_pos ha (sq_pos_of_pos hn)]
end Sharp.Link