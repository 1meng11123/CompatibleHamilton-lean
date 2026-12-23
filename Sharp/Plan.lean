import Sharp.Rich
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C E B : Finset V}
    {u v x y : V} {s : V → ℤ} {T M : Multiset V} {k : ℤ} {b r : ℝ}

def score (s : V → ℤ) (M : Multiset V) : ℤ := (M.map s).sum

@[simp] lemma score_add : score s (M+T) = score s M + score s T := by
  simp [score]
@[simp] lemma score_one : score s {x} = s x := by simp [score]
@[simp] lemma score_zero : score s 0 = 0 := by simp [score]

def Alt (G : Graph V) (C : Finset V) (s : V → ℤ) :=
  ∀ x ∈ C, ∀ y, G.Adj x y → s x + s y = 0

lemma score_run (h : Run F u v y x M) (ha : Alt G C s) (hc : ∀ z ∈ M, z ∈ C) :
    2*score s M + s x - s v = 0 := by
  induction h with
  | nil => simp
  | @step a b x c d T e _ ih =>
    specialize ih (fun z hz => hc z (Multiset.mem_add.mpr (.inr hz)))
    have hb := ha b (hc b (by simp)) x e.last
    rw [score_add,score_one]
    omega

inductive Strip (F : System G) : V → V → Multiset V → Prop
  | point (x : V) : Strip F x x {x}
  | path {x i j y : V} {M : Multiset V} : G.Adj x i → G.Adj j y → Run F x i j y M →
      Strip F x y ({x}+M+{y})

inductive Plan (F : System G) (s : V → ℤ) : Multiset V → ℤ → Prop
  | nil : Plan F s 0 0
  | add {x y : V} {M T : Multiset V} {k : ℤ} : Strip F x y M → Plan F s T k →
      Plan F s (M+T) (2*score s M - s x - s y + k)

lemma Plan.single (hp : Plan F s M k) (x : V) : Plan F s ({x}+M) k := by
  simpa [two_mul] using Plan.add (.point x) hp

lemma Plan.extra (hp : Plan F s M k) (E : Finset V) : Plan F s (E.val+M) k := by
  induction E using Finset.induction_on with
  | empty => simpa
  | insert x S hx ih => rw [put hx,add_assoc];exact ih.single x

lemma Strip.ends (h : Strip F x y M) : x ∈ M ∧ y ∈ M := by
  cases h <;> simp

variable [Fintype V]
def Access (G : Graph V) (C E : Finset V) (d : ℝ) :=
  ∀ x ∈ E, d ≤ deg G.Adj C x

lemma fresh (h : b+r+1 < deg G.Adj C x) (hb : BoundedAt F b)
    (hB : (B.card:ℝ) ≤ r) (e : G.Adj x y) :
    ∃ z ∈ C, z ∉ B ∧ Turn F y x z := by
  obtain ⟨z,hz,hz'⟩ := avoiding (lt_of_lt_of_le (by linarith :
    (B.card:ℝ) < deg G.Adj C x - b - 1) (choices hb e))
  exact ⟨z,(mem_filter.mp hz).1,hz',(mem_filter.mp hz).2⟩

lemma extend_strip (hp : Strip F x y M) (hb : BoundedAt F b) (hb0 : 0 ≤ b)
    (hx : b+B.card+2 < deg G.Adj C x) (hy : b+B.card+2 < deg G.Adj C y) :
    ∃ a ∈ C, a ∉ B ∧ ∃ c ∈ C, c ∉ insert a B ∧
      G.Adj a x ∧ G.Adj y c ∧ Run F a x y c M := by
  cases hp with
  | point =>
    obtain ⟨a,ha,ha'⟩ := avoiding (show (B.card:ℝ) < (C.filter (G.Adj x)).card by
      change _ < deg G.Adj C x;linarith)
    obtain ⟨ha,e⟩ := mem_filter.mp ha
    obtain ⟨c,hc,hc',g⟩ := fresh (r:=(B.card:ℝ)+1) (C:=C)
      (by linarith) hb (cins a B) e
    exact ⟨a,ha,ha',c,hc,hc',e.symm,g.last,g.run⟩
  | path e f hr =>
    obtain ⟨a,ha,ha',ht⟩ := fresh (B:=B) (r:=B.card) (C:=C) (by linarith) hb le_rfl e
    obtain ⟨c,hc,hc',g⟩ := fresh (r:=(B.card:ℝ)+1) (C:=C) (by linarith) hb
      (cins a B) f.symm
    exact ⟨a,ha,ha',c,hc,hc',ht.last.symm,g.last,(ht.rev.run.cat hr).cat g.run⟩
end Sharp.Link