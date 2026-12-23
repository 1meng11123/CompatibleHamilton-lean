import Sharp.Run
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {A B C D : Finset V} {r s : V → V → Prop} {u : ℝ}

def deg (r : V → V → Prop) (C : Finset V) (x : V) : ℝ :=
  ((C.filter (r x)).card : ℝ)
def count (r : V → V → Prop) (A B : Finset V) := ∑ x ∈ A, deg r B x

lemma deg_sum (x : V) : deg r C x = ∑ y ∈ C, if r x y then (1:ℝ) else 0 := by
  simp [deg]
lemma swap : count r A B = count (flip r) B A := by
  simp only [count,deg_sum,flip];rw [sum_comm];rfl

lemma deg_le (x : V) : deg r C x ≤ C.card := by
  exact Nat.cast_le.mpr (card_filter_le _ _)
lemma deg_nn (x : V) : 0 ≤ deg r C x := Nat.cast_nonneg _
lemma row (h : ∀ x ∈ A, u ≤ deg r B x) : A.card * u ≤ count r A B := by
  simpa [count] using sum_le_sum h
lemma cap (h : ∀ x ∈ A, deg r B x ≤ u) : count r A B ≤ A.card * u := by
  simpa [count] using sum_le_sum h
lemma total : count r A B ≤ (A.card:ℝ)*B.card := cap fun _ _ => deg_le _
lemma nonneg : 0 ≤ count r A B := sum_nonneg fun _ _ => deg_nn _
lemma mono (ha : A ⊆ C) (hb : B ⊆ D) (h : ∀ x ∈ A, ∀ y ∈ B, r x y → s x y) :
    count r A B ≤ count s C D := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ha (f:=deg s D) (fun _ _ _ => deg_nn _))
  apply sum_le_sum
  intro x hx
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hb hy,h x hx y hy he⟩

lemma splitL (h : A ⊆ C) :
    count r C B = count r A B + count r (C \ A) B := by
  unfold count
  rw [add_comm,sum_sdiff h]
lemma splitR (h : A ⊆ C) :
    count r B C = count r B A + count r B (C \ A) := by
  rw [swap,splitL h,← swap,← swap (r:=r) (B:=C \ A)]

lemma diff_bound {K : Finset V} (h : C ⊆ A ∪ B ∪ K) :
    (C.card:ℝ) ≤ A.card + (B.card:ℝ) + K.card := by
  exact_mod_cast (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

lemma avoiding (h : (B.card:ℝ) < A.card) : ∃ x ∈ A, x ∉ B := by
  by_contra! H
  exact (not_le.mpr h) (Nat.cast_le.mpr (card_le_card (fun _ => H _)))

lemma castle (h : A ⊆ B) : (A.card : ℝ) ≤ B.card := Nat.cast_le.mpr (card_le_card h)
lemma cunion (A B : Finset V) : ((A ∪ B).card:ℝ) ≤ A.card + (B.card:ℝ) := by
  exact_mod_cast card_union_le A B
lemma cins (x : V) (A : Finset V) : ((insert x A).card:ℝ) ≤ A.card + 1 := by
  exact_mod_cast card_insert_le x A
lemma csub (h : A ⊆ B) : ((B \ A).card:ℝ) = B.card - (A.card:ℝ) := by
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

variable [Fintype V] {G H : Graph V} {F : System G} {b : ℝ}

lemma graph_count : count G.Adj A B = ordered G A B := by
  unfold count ordered deg
  congr 1
  funext x
  have he : B.filter (G.Adj x) = nb G x ∩ B := by ext; simp [and_comm]
  rw [he]

lemma choices (h : BoundedAt F b) {x y : V} (e : G.Adj x y) :
    ((A.filter (fun z => Turn F y x z)).card:ℝ) ≥ deg G.Adj A x - b - 1 := by
  have hs : A.filter (G.Adj x) ⊆ A.filter (fun z => Turn F y x z) ∪
      univ.filter (F.bad x y) ∪ {y} := by
    intro z hz
    obtain ⟨ha,he⟩ := mem_filter.mp hz
    simp only [mem_union,mem_filter,mem_univ,true_and,mem_singleton]
    by_cases hy : F.bad x y z
    · exact Or.inl (Or.inr hy)
    by_cases hyz : z = y
    · exact Or.inr hyz
    exact Or.inl (Or.inl ⟨ha,⟨e.symm,he,Ne.symm hyz,hy⟩⟩)
  have hi := diff_bound hs
  rw [card_singleton,Nat.cast_one] at hi
  unfold deg
  linarith [h _ _ e]

end Sharp.Link