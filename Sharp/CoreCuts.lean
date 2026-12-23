import Sharp.Twins
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {C U A B : Finset V} {s : V → ℤ}

def Core (G : Graph V) (C : Finset V) :=
  ∀ z ∈ C, 9/10*(C.card:ℝ) ≤ deg G.Adj C z

lemma deg_inside (hu : U ⊆ C) (x : V) :
    deg G.Adj C x - ((C.card:ℝ)-U.card) ≤ deg G.Adj U x := by
  rw [split_deg hu]
  have h := deg_le (r:=G.Adj) (C:=C \ U) x
  rw [csub hu] at h
  linarith

lemma Core.rich (h : Core G C) : Rich G C (1/100) := by
  intro a ha c hc _
  have hh : (C.filter (G.Adj a)).card * (8/10*(C.card:ℝ)) ≤
      count G.Adj (C.filter (G.Adj a)) (C.filter (G.Adj c)) := by
    apply row
    intro z hz
    have he : 9/10*(C.card:ℝ) ≤ (C.filter (G.Adj c)).card := h c hc
    linarith only [deg_inside (G:=G) (filter_subset (G.Adj c) C) z,he,h z (mem_filter.mp hz).1]
  have he : 9/10*(C.card:ℝ) ≤ (C.filter (G.Adj a)).card := h a ha
  linarith only [hh,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) C.card),
    sq_nonneg (C.card:ℝ)]

lemma split_count (h : A ⊆ C) :
    count G.Adj C C = count G.Adj A A + 2*count G.Adj A (C \ A) +
      count G.Adj (C \ A) (C \ A) := by
  rw [splitL h,splitR h,splitR (B:=C \ A) h,count_symm (X:=C \ A) (Y:=A)]
  ring

lemma Twin.indep {i : ℤ} (ht : Twin G C s) (ha : A ⊆ C)
    (h : ∀ x ∈ A, s x = i) : count G.Adj A A ≤ 0 := by
  apply le_trans (b:=(A.card:ℝ)*0) _ (by simp)
  apply cap
  intro x hx
  have hh : A.filter (G.Adj x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    have he := ht.alt x (ha hx) y e
    rcases ht.signs x with h1|h1 <;> linarith [h _ hx,h _ hy]
  simp [deg,hh]

lemma Twin.inside (ht : Twin G C s) (hu : U ⊆ C) :
    count G.Adj U U ≤ (U.card:ℝ)^2/2 := by
  let A := U.filter fun z => s z = 1
  have ha : A ⊆ U := filter_subset _ _
  have h1 := ht.indep (i:=1) (ha.trans hu) (fun _ h => (mem_filter.mp h).2)
  have h2 := ht.indep (A:=U \ A) (i:=-1) (sdiff_subset.trans hu) (by
    intro z hz
    obtain ⟨hz,e⟩ := mem_sdiff.mp hz
    exact (ht.signs z).resolve_left (fun h => e (mem_filter.mpr ⟨hz,h⟩)))
  have h3 := total (r:=G.Adj) (A:=A) (B:=U \ A)
  rw [csub ha] at h3
  rw [split_count ha]
  linarith only [h1,h2,h3,sq_nonneg ((U.card:ℝ)-2*A.card)]

def FineCut (G : Graph V) (C : Finset V) :=
  ∀ U ⊆ C, (C.card:ℝ)/1600 ≤ U.card → (U.card:ℝ) ≤ C.card/2 →
    1/40000*(C.card:ℝ)^2 ≤ count G.Adj U (C \ U)

lemma FineCut.cuts (h : FineCut G C) : Cuts G C (1/40000) := by
  intro U hu h1 h2
  rcases le_total (U.card:ℝ) (C.card/2:ℝ) with hi|hi
  · exact h U hu h1 hi
  have he := h (C \ U) sdiff_subset h2 (by rw [csub hu];linarith)
  rw [Finset.sdiff_sdiff_eq_self hu,count_symm] at he
  exact he

lemma Core.cuts (h : Core G C) : Cuts G C (1/40000) := by
  apply FineCut.cuts
  intro U hu h1 h2
  have hi := row (A:=U) (fun z hz => h z (hu hz))
  rw [splitR hu] at hi
  linarith only [hi,total (r:=G.Adj) (A:=U) (B:=U),sq_nonneg (C.card:ℝ),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) C.card)]

lemma Twin.cuts (h : Twin G C s) : Cuts G C (1/40000) := by
  apply FineCut.cuts
  intro U hu h1 h2
  have hi := row (A:=U) (fun z hz => h.dense z (hu hz))
  rw [splitR hu] at hi
  linarith only [hi,h.inside hu,sq_nonneg (C.card:ℝ),
    mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) C.card)]
end Sharp.Link