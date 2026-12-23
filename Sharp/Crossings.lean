import Sharp.Dichotomy
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {A B : Finset V}
local notation "N" => (Fintype.card V : ℝ)

omit [Fintype V] in
lemma no_loop {z : V} (h : z ∈ A) : deg G.Adj A z + 1 ≤ A.card := by
  have hs : insert z (A.filter (G.Adj z)) ⊆ A := insert_subset h (filter_subset _ _)
  have ht := castle hs
  rw [card_insert_of_notMem (by simp),Nat.cast_add,Nat.cast_one] at ht
  exact ht

lemma away_cross (hd : Dense G (1/2)) (ha : 1 < A.card) (hb : B.Nonempty)
    (hp : Parts A B) (x : V) :
    ∃ a ∈ A, ∃ b ∈ B, a ≠ x ∧ G.Adj a b := by
  by_contra! h
  obtain ⟨a,ha',hax⟩ := avoiding (A:=A) (B:={x}) (by
    rw [card_singleton];exact Nat.cast_lt.mpr ha)
  have he : deg G.Adj B a ≤ 0 := by
    have h0 : B.filter (G.Adj a) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hh
      obtain ⟨hb,e⟩ := mem_filter.mp hh
      exact h a ha' b hb (by simpa using hax) e
    simp [deg,h0]
  obtain ⟨b,hb⟩ := hb
  have hg : deg G.Adj A b ≤ 1 := by
    apply castle (B:={x}) _ |>.trans (by simp)
    intro z hz
    obtain ⟨hz,e⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (by by_contra hn;exact h z hz b hb hn e.symm)
  have h1 := split_degree hd A a
  have h2 := split_degree hd A b
  rw [← hp.other] at h1 h2
  linarith only [h1,h2,hg,he,no_loop (G:=G) ha',no_loop (G:=G) hb,hp.sum]

lemma crossings (hd : Dense G (1/2)) (ha : 1 < A.card) (hb : 1 < B.card)
    (hp : Parts A B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ x ∈ A, ∃ y ∈ B, a ≠ x ∧ b ≠ y ∧ G.Adj a b ∧ G.Adj x y := by
  have ha' := card_pos.mp (show 0 < A.card by omega)
  have hb' := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨z,hz⟩ := id ha'
  obtain ⟨a,ha0,b,hb0,_,e⟩ := away_cross hd ha hb' hp z
  obtain ⟨x,hx,y,hy,hx',f⟩ := away_cross hd ha hb' hp a
  by_cases h : y = b
  · subst y
    obtain ⟨w,hw,c,hc,hw',g⟩ := away_cross hd hb ha' hp.flip b
    by_cases he : c = a
    · subst c;exact ⟨a,ha0,w,hw,x,hx,b,hb0,hx'.symm,hw',g.symm,f⟩
    exact ⟨a,ha0,b,hb0,c,hc,w,hw,Ne.symm he,hw'.symm,e,g.symm⟩
  exact ⟨a,ha0,b,hb0,x,hx,y,hy,hx'.symm,Ne.symm h,e,f⟩
end Sharp.Link