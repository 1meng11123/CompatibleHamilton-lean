import Sharp.Lines
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C S : Finset V}
    {x i j y : V} {M T : Multiset V} {ρ k : ℝ} {cap : Ticket V → ℕ}

def Rich (G : Graph V) (C : Finset V) (ρ : ℝ) :=
  ∀ a ∈ C, ∀ c ∈ C, a ≠ c →
    ρ*(C.card:ℝ)^2 ≤ count G.Adj (C.filter (G.Adj a)) (C.filter (G.Adj c))

lemma pair_count (A B : Finset V) (r : V → V → Prop) :
    count r A B = (((A ×ˢ B).filter fun w => r w.1 w.2).card:ℝ) := by
  simp only [count,deg_sum]
  rw [← sum_product' (f:=fun x y => if r x y then (1:ℝ) else 0)]
  simp

lemma middle_count {r : Ticket V} (h : r.two = false) (a c : V) :
    count G.Adj (C.filter (G.Adj a)) (C.filter (G.Adj c)) =
      (((C ×ˢ C).filter (r.pairs F a c)).card:ℝ) := by
  rw [pair_count]
  congr 2
  ext w
  simp only [mem_filter,mem_product,Ticket.pairs,Ticket.middle,h,Bool.false_eq_true,if_false]
  tauto

lemma Component.load (h : Component F C M) (hr : Rich G C ρ) :
    ∃ r, Load F C ρ r M := by
  cases h with
  | @point x hx =>
    refine ⟨.one x,⟨hx,hx,hx,hx,fun _ => rfl,fun hn => (hn rfl).elim,?_⟩,Ticket.one_load _⟩
    intro a ha c hc hne _ _
    rw [← middle_count rfl]
    exact hr a ha c hc hne
  | @path x i M h =>
    obtain ⟨hx,hi,he,j,hj,y,hy,T,hg,rfl,ht⟩ := h.ends
    refine ⟨.path x i j y,⟨hx,hi,hj,hy,fun h => (he.ne.symm h).elim,
      fun _ => ⟨he,hg.symm⟩,?_⟩,Ticket.path_load he ht⟩
    intro a ha c hc hne _ _
    rw [← middle_count rfl]
    exact hr a ha c hc hne

def Packed (F : System G) (C : Finset V) (ρ : ℝ) (n : ℕ) (M : Multiset V) :=
  ∀ (cap : Ticket V → ℕ) (i : ℕ), Enough F C ρ ((i:ℝ)+n) cap →
    Fits (Load F C ρ) cap i M

lemma packed_nil {n : ℕ} : Packed F C ρ n 0 := fun _ _ _ => .nil _

lemma pack_one {n : ℕ} {r : Ticket V} (h : Load F C ρ r T)
    (ht : Packed F C ρ n M) : Packed F C ρ (n+1) (T+M) := by
  intro cap i he
  refine .cons h ?_ (ht _ _ ?_)
  · have hx := he r h.1
    rw [Nat.cast_add,Nat.cast_one] at hx
    exact Nat.cast_lt (α:=ℝ) |>.mp (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  intro r hr
  rw [Nat.cast_add,Nat.cast_one]
  have hx := he r hr
  rw [Nat.cast_add,Nat.cast_one] at hx
  linarith

lemma Packed.fit {n : ℕ} (h : Packed F C ρ n M) (he : Enough F C ρ k cap)
    (hn : (n:ℝ) ≤ k) : Fits (Load F C ρ) cap 0 M :=
  h cap 0 (fun r hr => by simpa using hn.trans (he r hr))

lemma pack {n : ℕ} (hr : Rich G C ρ) (h : Forest F C n M) : Packed F C ρ n M := by
  induction h with
  | nil => exact packed_nil
  | add h _ ih =>
    obtain ⟨_,h⟩ := h.load hr
    exact pack_one h ih

theorem fit_cover (hr : Rich G C ρ) (he : Enough F C ρ k cap) (hs : S ⊆ C)
    (h : Cover F S k) : Fits (Load F C ρ) cap 0 S.val := by
  obtain ⟨n,hn,hf⟩ := toForest hs h
  exact (pack hr hf).fit he hn

lemma cpartition (h : S ⊆ C) : (C \ S).val + S.val = C.val := by
  rw [← combine sdiff_disjoint,sdiff_union_of_subset h]

variable [Fintype V]
lemma large_rich {η : ℝ} (hd : Dense G (1/2)) (h : Large G η ρ) (he : 0 < η) :
    Rich G univ ρ := by
  intro a _ c _ _
  rw [graph_count,card_univ]
  have hx (x : V) : (1/2-η)*Fintype.card V ≤ (nb G x).card := by
    linarith [hd x,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  exact h _ _ (hx a) (hx c)
end Sharp.Link