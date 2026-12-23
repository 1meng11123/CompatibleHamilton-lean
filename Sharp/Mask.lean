import Sharp.Twins
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G H : Graph V} {F : System G} {A B E C : Finset V}
    {s : V → ℤ} {x : V} {b : ℝ}

def mask (G : Graph V) (s : V → ℤ) (E : Finset V) : Graph V where
  Adj x y := G.Adj x y ∧ (s x + s y = 0 ∨ x ∈ E ∧ y ∈ E)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.imp (fun e => (add_comm _ _).trans e) And.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma masked : mask G s E ≤ G := fun _ _ e => e.1

variable [Fintype V]
lemma mask_alt : Alt (mask G s E) (univ \ E) s :=
  fun _ hx _ e => e.2.resolve_right (fun h => (mem_sdiff.mp hx).2 h.1)

lemma mask_deg (hc : C = univ \ E) (hs : ∀ z ∈ A, s x + s z = 0) :
    deg G.Adj A x ≤ deg (mask G s E).Adj C x + E.card := by
  have h : A.filter (G.Adj x) ⊆ C.filter ((mask G s E).Adj x) ∪ E := by
    intro z hz
    by_cases he : z ∈ E
    · exact mem_union_right _ he
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    exact mem_union_left _ (mem_filter.mpr ⟨by simp [hc,he],e,.inl (hs z hz)⟩)
  exact (castle h).trans (cunion _ _)

def sign (A : Finset V) (x : V) : ℤ := if x ∈ A then 1 else -1
omit [Fintype V] in
lemma pos (hx : x ∈ A) : sign A x = 1 := by simp [sign,hx]
lemma Parts.neg (h : Parts A B) (hx : x ∈ B) : sign A x = -1 := by
  simp [sign,disjoint_right.mp h.dis hx]

lemma thin_bound (h : H ≤ G) (hb : BoundedAt F b) : BoundedAt (thin F H) b := by
  intro x y e
  exact le_trans (castle (fun _ hz => mem_filter.mpr
    ⟨mem_univ _,(mem_filter.mp hz).2.2.2⟩)) (hb x y (h e))

lemma thin_hamilton (h : H ≤ G) (hh : Hamilton (thin F H)) : Hamilton F := by
  obtain ⟨K,⟨hk,hd⟩,hc,he⟩ := hh
  exact ⟨K,⟨hk.trans h,hd⟩,hc,fun x y z e g h => he x y z e g ⟨hk e,hk g,h⟩⟩

local notation "N" => (Fintype.card V : ℝ)
lemma mask_side {Z : Finset V} {ζ : ℝ} (h : Split A B Z ζ)
    (hz : ζ < 1/100000) (hc : 99/100*N ≤ C.card) (x : V) :
    ((C.filter (fun z => sign A x + sign A z = 0)).card:ℝ) ≤ 52/100*C.card := by
  have hs := mul_le_mul_of_nonneg_right hz.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  rcases h.toParts.cases x with hx|hx
  · apply le_trans (castle (B:=B) _) (by linarith [h.flip.upper])
    intro z hz
    exact (h.toParts.cases z).resolve_left (fun he =>
      by linarith [pos hx,pos he,(mem_filter.mp hz).2])
  · apply le_trans (castle (B:=A) _) (by linarith [h.upper])
    intro z hz
    exact (h.toParts.cases z).resolve_right (fun he =>
      by linarith [h.toParts.neg hx,h.toParts.neg he,(mem_filter.mp hz).2])
end Sharp.Link