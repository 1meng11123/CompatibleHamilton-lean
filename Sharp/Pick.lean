import Sharp.Ticket
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C B : Finset V}
  {a c p q : V} {b θ ρ : ℝ} {R : Finset (Ticket V)} {w : Ticket V → ℝ}

set_option maxHeartbeats 800000
def away (B : Finset V) (P : Ticket V → V → Prop) (r : Ticket V) (x : V) := x ∉ B ∧ P r x
def far (B : Finset V) (F : System G) (a c : V) (r : Ticket V) (v : V × V) :=
  v.1 ∉ B ∧ v.2 ∉ B ∧ r.pairs F a c v
def dual (F : System G) (a p q x : V) := Turn F x a p ∧ Turn F x a q
lemma pick {P : Ticket V → V → Prop}
    (hw : ∀ r, 0 < w r) (hR : R.Nonempty) (ht : 0 < θ) (hc : C.Nonempty)
    (hB : (B.card:ℝ) ≤ θ*C.card)
    (h : ∀ r ∈ R, 2*θ*C.card ≤ ((C.filter (P r)).card:ℝ)) :
    ∃ x ∈ C, x ∉ B ∧ ∃ S : Finset (Ticket V), S.Nonempty ∧
      θ * massAt w R ≤ massAt w S ∧ ∀ r ∈ S, r ∈ R ∧ P r x := by
  let Q := away B P
  have hh (r) (hr : r ∈ R) : θ*C.card ≤ ((C.filter (Q r)).card:ℝ) := by
    have hs : C.filter (P r) ⊆ C.filter (Q r) ∪ B := by
      intro x hx
      simp only [Q,away,mem_union,mem_filter] at *
      tauto
    linarith only [(castle hs).trans (cunion _ _),hB,h r hr]
  obtain ⟨x,hx,hn,hm⟩ := average (p:=Q) hw hR ht hc hh
  obtain ⟨r,hr⟩ := hn
  exact ⟨x,hx,(mem_filter.mp hr).2.1,R.filter (fun r => Q r x),⟨r,hr⟩,hm,fun _ h =>
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩⟩

lemma pickPair (hw : ∀ r, 0 < w r) (hR : R.Nonempty) (ht : 0 < θ) (hc : C.Nonempty)
    (hB : (B.card:ℝ) ≤ θ*C.card)
    (h : ∀ r ∈ R, 4*θ*(C.card:ℝ)^2 ≤ (((C ×ˢ C).filter (r.pairs F a c)).card:ℝ)) :
    ∃ p ∈ C, p ∉ B ∧ ∃ q ∈ C, q ∉ insert p B ∧
      ∃ S : Finset (Ticket V), S.Nonempty ∧ θ * massAt w R ≤ massAt w S ∧
        ∀ r ∈ S, r ∈ R ∧ r.pairs F a c (p,q) := by
  let Q := far B F a c
  have hh (r) (hr : r ∈ R) :
      θ*(C ×ˢ C).card ≤ (((C ×ˢ C).filter (Q r)).card:ℝ) := by
    have hs : (C ×ˢ C).filter (r.pairs F a c) ⊆
        (C ×ˢ C).filter (Q r) ∪ (B ×ˢ C) ∪ (C ×ˢ B) := by
      intro x hx
      simp only [Q,far,mem_union,mem_filter,mem_product] at *
      tauto
    have hh := (castle hs).trans (show _ ≤ (((C ×ˢ C).filter (Q r)).card:ℝ) + ((B ×ˢ C).card:ℝ) + (C ×ˢ B).card from by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [card_product,Nat.cast_mul] at hh ⊢
    linarith only [hh,h r hr,mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α:=ℝ) C.card),
      mul_nonneg ht.le (sq_nonneg (C.card:ℝ))]
  obtain ⟨⟨p,q⟩,hx,hn,hm⟩ := average (p:=Q) hw hR ht (hc.product hc) hh
  obtain ⟨r,hr⟩ := hn
  obtain ⟨hp,hq,_,_,he⟩ := (mem_filter.mp hr).2
  have hne : p ≠ q := by
    change r.middle F p q at he
    unfold Ticket.middle at he
    split at he <;> exact he.ne
  exact ⟨p,(mem_product.mp hx).1,hp,q,(mem_product.mp hx).2,
    by simp [hne.symm,hq],R.filter (fun r => Q r (p,q)),⟨r,hr⟩,hm,fun _ h =>
      ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2.2⟩⟩

variable [Fintype V]
structure Room (F : System G) (C : Finset V) (b θ : ℝ) : Prop where
  bounded : BoundedAt F b
  nonneg : 0 ≤ b
  minDeg : ∀ z ∈ C, 2*b+(C.card:ℝ)/10 ≤ deg G.Adj C z
  pos : 0 < θ
  small : θ ≤ 1/100
  big : 100 ≤ (C.card:ℝ)

lemma Room.space (H : Room F C b θ) {a : V} (ha : a ∈ C) :
    2*θ*C.card ≤ deg G.Adj C a - 2*b - 2 := by
  linarith [H.minDeg a ha,H.big,mul_le_mul_of_nonneg_right H.small
    (Nat.cast_nonneg (α:=ℝ) C.card)]

lemma Room.left (H : Room F C b θ) {r : Ticket V} (h : r.good F C ρ) :
    2*θ*C.card ≤ ((C.filter (r.left F)).card:ℝ) := by
  by_cases e : r.i = r.x
  · have he : C.filter (r.left F) = C.filter (G.Adj r.x) := by
      ext; simp [Ticket.left,e,SimpleGraph.adj_comm (v:=r.x)]
    rw [he]
    change _ ≤ deg G.Adj C r.x
    linarith [H.space h.1,H.nonneg]
  have h' := choices (A:=C) H.bounded (h.2.2.2.2.2.1 e).1
  apply le_trans _ (show ((C.filter (Turn F r.i r.x)).card:ℝ) ≤ ((C.filter (r.left F)).card:ℝ) from ?_)
  · linarith [H.space h.1,H.nonneg]
  apply castle
  intro x hx
  obtain ⟨hc,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hc,ht.last.symm,fun _ => ht.rev⟩

lemma Room.right (H : Room F C b θ) {r : Ticket V} (h : r.good F C ρ)
    (hl : r.left F a) : 2*θ*C.card ≤ ((C.filter (r.right F a)).card:ℝ) := by
  have hc : r.stop ∈ C := by
    unfold Ticket.stop;split
    · exact h.1
    · exact h.2.2.2.1
  let z := if r.i = r.x then a else r.j
  have e : G.Adj r.stop z := by
    unfold z;split
    · rename_i he;rw [h.2.2.2.2.1 he];exact hl.1.symm
    · rename_i he;exact (h.2.2.2.2.2.1 he).2
  have h' := choices (A:=C) H.bounded e
  apply le_trans _ (show ((C.filter (Turn F z r.stop)).card:ℝ) ≤ ((C.filter (r.right F a)).card:ℝ) from ?_)
  · linarith [H.space hc,H.nonneg]
  apply castle
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,ht.last.symm,?_⟩
  unfold z at ht
  split
  · rename_i he;rw [if_pos he,h.2.2.2.2.1 he] at ht;exact ht
  · rename_i he;rw [if_neg he] at ht;exact ht

lemma Room.both (H : Room F C b θ) (ha : a ∈ C) (hp : G.Adj a p) (hq : G.Adj a q) :
    2*θ*C.card ≤ ((C.filter (dual F a p q)).card:ℝ) := by
  let S := C.filter (Turn F p a)
  let T := C.filter (dual F a p q)
  have hs : S ⊆ T ∪ univ.filter (F.bad a q) ∪ {q} := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    by_cases h : x = q
    · exact mem_union_right _ (mem_singleton.mpr h)
    by_cases g : F.bad a q x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hx,ht.rev,ht.last.symm,hq,h,fun h => g (F.symm h)⟩))
  have hi := diff_bound hs
  rw [card_singleton,Nat.cast_one] at hi
  have he : deg G.Adj C a - b - 1 ≤ (S.card:ℝ) := choices H.bounded hp
  change _ ≤ (T.card:ℝ)
  linarith [H.space ha,H.bounded _ _ hq]
end Sharp.Link