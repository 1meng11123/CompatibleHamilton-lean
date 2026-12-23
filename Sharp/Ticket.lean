import Sharp.Loads
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
  {x i j y a c p q : V} {ρ : ℝ}

structure Ticket (V : Type) where
  x : V
  i : V
  j : V
  y : V
  two : Bool

namespace Ticket
variable (r : Ticket V)
def stop := if r.two then r.x else r.y
def left (F : System G) (a : V) :=
  G.Adj a r.x ∧ (r.i ≠ r.x → Turn F a r.x r.i)
def right (F : System G) (a c : V) :=
  G.Adj c r.stop ∧ if r.i = r.x then Turn F a r.x c else Turn F r.j r.stop c
def tail (_p q : V) := if r.two then r.y else q
def head (p _q : V) := if r.two then r.y else p
def middle (F : System G) (p q : V) :=
  if r.two then Turn F p r.y q else G.Adj p q
def pairs (F : System G) (a c : V) (w : V × V) :=
  G.Adj a w.1 ∧ G.Adj c w.2 ∧ r.middle F w.1 w.2
def good (F : System G) (C : Finset V) (ρ : ℝ) :=
  r.x ∈ C ∧ r.i ∈ C ∧ r.j ∈ C ∧ r.y ∈ C ∧
  (r.i = r.x → r.stop = r.x) ∧ (r.i ≠ r.x → G.Adj r.x r.i ∧ G.Adj r.stop r.j) ∧
  ∀ a ∈ C, ∀ c ∈ C, a ≠ c → G.Adj a r.x → G.Adj c r.stop →
    ρ*(C.card:ℝ)^2 ≤ (((C ×ˢ C).filter (r.pairs F a c)).card:ℝ)

def payload (F : System G) (M : Multiset V) :=
  ∀ a c p q, r.left F a → r.right F a c → r.middle F p q →
    ∃ X Y : Multiset V, M = X + Y ∧ Run F a r.x r.stop c X ∧
      Run F p (r.tail p q) (r.head p q) q Y

lemma ends (h : r.middle F p q) : G.Adj p (r.tail p q) ∧ G.Adj q (r.head p q) := by
  unfold middle at h
  unfold tail head
  split at h
  · rename_i he; simp only [he,if_true]; exact ⟨h.first,h.last.symm⟩
  · rename_i he; simp only [he]; exact ⟨h,h.symm⟩

def path (x i j y : V) : Ticket V := ⟨x,i,j,y,false⟩
def one (x : V) : Ticket V := ⟨x,x,x,x,false⟩
def pair (x y : V) : Ticket V := ⟨x,x,x,y,true⟩

lemma path_load {M : Multiset V} (hi : G.Adj x i) (h : Run F x i j y M) :
    (path x i j y).payload F ({x}+M+{y}) := by
  intro a c p q ha hc hm
  refine ⟨_,0,(add_zero _).symm,?_,.nil _ _⟩
  have he : Turn F j y c := by simpa [path,right,stop,hi.ne.symm] using hc.2
  exact ((ha.2 hi.ne.symm).run.cat h).cat he.run

lemma one_load (x : V) : (one x).payload F {x} := by
  intro a c p q ha hc hm
  have he : Turn F a x c := by simpa [one] using hc.2
  exact ⟨_,0,(add_zero _).symm,he.run,.nil _ _⟩

lemma pair_load (x y : V) : (pair x y).payload F ({x}+{y}) := by
  intro a c p q ha hc hm
  have he : Turn F a x c := by simpa [pair] using hc.2
  have hf : Turn F p y q := hm
  exact ⟨_,_,rfl,he.run,hf.run⟩
end Ticket

def raw (C : Finset V) :=
  (C ×ˢ C ×ˢ C ×ˢ C ×ˢ (univ : Finset Bool)).image fun w =>
    Ticket.mk w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2

def records (F : System G) (C : Finset V) (ρ : ℝ) :=
  (raw C).filter fun r => r.good F C ρ

lemma mem_records {r : Ticket V} : r ∈ records F C ρ ↔ r.good F C ρ := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_image.mpr ⟨(r.x,r.i,r.j,r.y,r.two),by simp [h.1,h.2.1,h.2.2.1,h.2.2.2.1],rfl⟩

lemma record_card : ((records F C ρ).card:ℝ) ≤ 2*(C.card:ℝ)^4 := by
  apply Nat.cast_le (α:=ℝ) |>.mpr (card_filter_le _ _) |>.trans
  unfold raw
  apply (Nat.cast_le (α:=ℝ) |>.mpr card_image_le).trans
  simp only [card_product,card_univ,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

def Load (F : System G) (C : Finset V) (ρ : ℝ) (r : Ticket V) (M : Multiset V) :=
  r.good F C ρ ∧ r.payload F M
end Sharp.Link