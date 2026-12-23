import Sharp.BalanceEdges
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
  {x y i j a c : V} {s : V → ℤ} {M : Multiset V}

local notation "n" => (C.card:ℝ)
structure Twin (G : Graph V) (C : Finset V) (s : V → ℤ) : Prop where
  alt : Alt G C s
  signs : ∀ x : V, s x = 1 ∨ s x = -1
  side : ∀ x ∈ C, ((C.filter (fun z => s x + s z = 0)).card:ℝ) ≤ 52/100*(C.card:ℝ)
  dense : ∀ x ∈ C, 48/100*(C.card:ℝ) ≤ deg G.Adj C x

lemma Twin.common (h : Twin G C s) (hx : x ∈ C) (hy : y ∈ C) (he : s x = s y) :
    44/100*n ≤ deg G.Adj (C.filter (G.Adj x)) y := by
  let X := C.filter (G.Adj x)
  let Y := C.filter (G.Adj y)
  have hu : X ∪ Y ⊆ C.filter (fun z => s x + s z = 0) := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨hz,e⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,h.alt x hx z e⟩
    · obtain ⟨hz,e⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,by rw [he];exact h.alt y hy z e⟩
  have hv : ((X ∪ Y).card:ℝ) + (X ∩ Y).card = X.card + (Y.card:ℝ) := by
    exact_mod_cast card_union_add_card_inter X Y
  have hl : 48/100*n ≤ X.card := h.dense x hx
  have hr : 48/100*n ≤ Y.card := h.dense y hy
  have hh : X.filter (G.Adj y) = X ∩ Y := by ext; simp [X,Y];tauto
  change _ ≤ ((X.filter (G.Adj y)).card:ℝ)
  rw [hh]
  linarith only [hl,hr,hv,(castle hu).trans (h.side x hx)]

lemma Twin.path (h : Twin G C s) (hx : x ∈ C) (hy : y ∈ C) (hi : i ∈ C) (hj : j ∈ C)
    (he : s x + s y = 0) (e : G.Adj x i) (g : G.Adj j y) :
    (Ticket.path x i j y).good F C (1/100) := by
  refine ⟨hx,hi,hj,hy,fun h => (e.ne.symm h).elim,fun _ => ⟨e,g.symm⟩,?_⟩
  intro a ha c hc _ hax hcy
  rw [← middle_count rfl]
  have hc' := h.alt c hc y hcy
  have ha' := h.alt a ha x hax
  have hr : (C.filter (G.Adj a)).card * (44/100*n) ≤
      count G.Adj (C.filter (G.Adj a)) (C.filter (G.Adj c)) := by
    apply row
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact h.common hc hp (by linarith [h.alt a ha p hp'])
  have hl : 48/100*n ≤ (C.filter (G.Adj a)).card := h.dense a ha
  linarith only [hr,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) C.card),sq_nonneg n]

variable [Fintype V]
lemma Twin.pair (h : Twin G C s) (hx : x ∈ C) (hy : y ∈ C)
    (he : s x + s y = 0) (hb : BoundedAt F (n/5)) (hn : 100 ≤ n) :
    (Ticket.pair x y).good F C (1/100) := by
  refine ⟨hx,hx,hx,hy,fun _ => rfl,fun h => (h rfl).elim,?_⟩
  intro a ha c hc _ hax hcx
  let P := (C.filter (G.Adj a)).filter (G.Adj y)
  let Q := (C.filter (G.Adj c)).filter (G.Adj y)
  have hp : 44/100*n ≤ P.card := h.common ha hy (by linarith [h.alt a ha x hax])
  have hq : 44/100*n ≤ Q.card := h.common hc hy (by linarith [h.alt c hc x hcx])
  have hh : P.card * (n/5) ≤ count (fun p q => Turn F p y q) P Q := by
    apply row
    intro p hP
    have h0 : G.Adj y p := (mem_filter.mp hP).2
    have h1 := choices (A:=Q) hb h0
    have eq : Q.filter (G.Adj y) = Q := filter_true_of_mem (fun _ h => (mem_filter.mp h).2)
    unfold deg at h1
    rw [eq] at h1
    change _ ≤ ((Q.filter (Turn F p y)).card:ℝ)
    linarith only [h1,hq,hn]
  have hl : 1/100*n^2 ≤ count (fun p q => Turn F p y q) P Q := by
    linarith only [hh,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) C.card),sq_nonneg n]
  apply hl.trans
  rw [pair_count]
  apply castle
  intro w hw
  obtain ⟨hw,ht⟩ := mem_filter.mp hw
  obtain ⟨hp,hq⟩ := mem_product.mp hw
  obtain ⟨hp,ea⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hq,ec⟩ := mem_filter.mp (mem_filter.mp hq).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ea,ec,ht⟩
end Sharp.Link