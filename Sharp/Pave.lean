import Sharp.Augment
import Sharp.Plan
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {A S T : Finset V}
    {m k : ℕ} {s : V → ℤ} {b d : ℝ}

def thin (F : System G) (H : Graph V) : System H where
  bad x y z := H.Adj x y ∧ H.Adj x z ∧ F.bad x y z
  symm := fun h => ⟨h.2.1,h.1,F.symm h.2.2⟩
  valid := fun h => ⟨h.1,h.2.1,(F.valid h.2.2).2.2⟩

inductive Paved (F : System G) : Finset V → ℕ → Prop
  | nil : Paved F ∅ 0
  | edge {S : Finset V} {k : ℕ} {x y : V} : Paved F S k → G.Adj x y → x ∉ S →
      y ∉ S → Paved F (insert x (insert y S)) (k+1)
  | two {S : Finset V} {k : ℕ} {x y z : V} : Paved F S k → Turn F x y z →
      x ∉ S → y ∉ S → z ∉ S → Paved F (insert x (insert y (insert z S))) (k+2)

lemma Matching.paved (h : Matching G k S) : Paved F S k := by
  induction h with
  | nil => exact .nil
  | edge e hx hy _ ih => exact .edge ih e hx hy

lemma Paved.size (h : Paved F S k) : S.card ≤ 2*k := by
  induction h with
  | nil => simp
  | @edge S k x y _ e hx hy ih =>
    rw [card_insert_of_notMem (by simp [e.ne,hx]),card_insert_of_notMem hy];omega
  | @two S k x y z _ e hx hy hz ih =>
    rw [card_insert_of_notMem (by simp [e.first.ne,e.ne,hx]),
      card_insert_of_notMem (by simp [e.last.ne,hy]),card_insert_of_notMem hz];omega

lemma Paved.plan {H : Graph V} (h : Paved F S k)
    (hl : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y)
    (hs : ∀ x ∈ S, s x = 1) : Plan (thin F H) s S.val (2*(k:ℤ)) := by
  induction h with
  | nil => simpa using Plan.nil (F:=thin F H) (s:=s)
  | @edge S k x y _ e hx hy ih =>
    simp only [forall_mem_insert] at hs hl
    have he : H.Adj x y := hl.1.2.1 e
    specialize ih (fun a ha => (hl.2.2 a ha).2.2) hs.2.2
    have hp := Plan.add (.path he he (.nil _ _)) ih
    rw [put (by simp [e.ne,hx]),put hy,← add_assoc]
    simp only [score_add,score_zero,score_one] at hp
    simpa [hs.1,hs.2.1,mul_add,add_comm] using hp
  | @two S k x y z _ e hx hy hz ih =>
    simp only [forall_mem_insert] at hs hl
    have he : Turn (thin F H) x y z :=
      ⟨hl.1.2.1 e.first,hl.2.1.2.2.1 e.last,e.ne,fun h => e.ok h.2.2⟩
    specialize ih (fun a ha => (hl.2.2.2 a ha).2.2.2) hs.2.2.2
    have hp := Plan.add (.path he.first he.last he.run) ih
    rw [put (by simp [e.first.ne,e.ne,hx]),put (by simp [e.last.ne,hy]),put hz,
      ← add_assoc,← add_assoc]
    simp only [score_add,score_one] at hp
    simpa [hs.1,hs.2.1,hs.2.2.1,mul_add,add_comm] using hp

variable [Fintype V]
lemma stars (hb : BoundedAt F b) (hb0 : 0 ≤ b)
    (hi : ∀ x ∈ T, b+d < deg G.Adj A x) (ht : T ⊆ A)
    (h : Paved F S m) (hs : S ⊆ A) (hd : Disjoint T S)
    (hk : k ≤ 2*T.card) (hc : (S.card:ℝ) + T.card + 2*k + 2 ≤ d) :
    ∃ U ⊆ A, Paved F U (m+k) := by
  induction T using Finset.induction_on generalizing S m k with
  | empty =>
    simp at hk
    exact ⟨S,hs,by simpa [hk]⟩
  | @insert x T hx ih =>
    by_cases hk0 : k = 0
    · exact ⟨S,hs,by simpa [hk0]⟩
    rw [card_insert_of_notMem hx] at hk hc
    rw [Nat.cast_add,Nat.cast_one] at hc
    rw [disjoint_insert_left] at hd
    rw [insert_subset_iff] at ht
    simp only [forall_mem_insert] at hi
    let B := insert x (T ∪ S)
    have hB : (B.card:ℝ) ≤ 1 + T.card + (S.card:ℝ) := by
      unfold B;linarith only [cins x (T ∪ S),cunion T S]
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    obtain ⟨y,hy,hy'⟩ := avoiding (show (B.card:ℝ) < (A.filter (G.Adj x)).card by
      change _ < deg G.Adj A x;linarith [hi.1])
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    by_cases hk1 : k = 1
    · rw [hk1];exact ⟨_,insert_subset ht.1 (insert_subset hy hs),
        .edge h e hd.1 (fun h => hy' (by simp [B,h]))⟩
    obtain ⟨z,hz,hz',he⟩ := fresh (C:=A) (r:=(B.card:ℝ)+1)
      (by linarith [hi.1]) hb (cins y B) e
    simp only [B,mem_insert,mem_union,not_or] at hy' hz'
    have hp := Paved.two h he hy'.2.2 hd.1 hz'.2.2.2
    have hsize : (↑(insert y (insert x (insert z S))).card:ℝ) =
        S.card + (3:ℝ) := by
      rw [card_insert_of_notMem (by simp [e.ne.symm,he.ne,hy'.2.2]),
        card_insert_of_notMem (by simp [he.last.ne,hd.1]),card_insert_of_notMem hz'.2.2.2]
      push_cast;ring
    rw [show m+k = (m+2)+(k-2) by omega]
    apply ih hi.2 ht.2 hp (insert_subset hy (insert_subset ht.1 (insert_subset hz hs)))
    · simp only [disjoint_insert_right];exact ⟨hy'.2.1,hx,hz'.2.2.1,hd.2⟩
    · omega
    · rw [hsize,Nat.cast_sub (by omega : 2 ≤ k),Nat.cast_ofNat];linarith
end Sharp.Link