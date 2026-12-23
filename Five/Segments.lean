import Five.Core
import Five.Bipartite
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link
variable {V : Type} {G H : Graph V} {F : System G} {J : System H}
  {a b c d x y : V} {M : Multiset V} {C : Finset V}

/-- The restriction to H of the system on the ambient graph. -/
def onGraph (F : System G) (H : Graph V) : System H where
  bad z i j := H.Adj z i ∧ H.Adj z j ∧ F.bad z i j
  symm := fun h => ⟨h.2.1,h.1,F.symm h.2.2⟩
  valid := fun h => ⟨h.1,h.2.1,(F.valid h.2.2).2.2⟩

lemma onGraph_bound [Fintype V] {t : ℝ} (hle : H ≤ G) (hf : BoundedAt F t) :
    BoundedAt (onGraph F H) t := by
  intro z i e
  apply le_trans _ (hf z i (hle e))
  apply castle
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2.2⟩

lemma ambient (hle : H ≤ G) (hr : Run (onGraph F H) a b c d M) :
    Run F a b c d M := by
  induction hr with
  | nil => exact .nil _ _
  | step t _ ih =>
    exact .step ⟨hle t.first,hle t.last,t.ne,fun h => t.ok ⟨t.first.symm,t.last,h⟩⟩ ih

/-- The list records the turn centres in traversal order, not just the vertex set. -/
inductive Ordered (F : System G) : V → V → V → V → List V → Prop
  | nil (a b : V) : Ordered F a b a b []
  | step {a b x c d : V} {T} : Turn F a b x → Ordered F b x c d T →
      Ordered F a b c d (b :: T)

lemma Ordered.run {L : List V} (h : Ordered F a b c d L) : Run F a b c d L := by
  induction h with
  | nil => exact .nil _ _
  | step e _ ih => have hh := Run.step e ih; rw [Multiset.singleton_add] at hh; exact hh

/-- An oriented prescribed segment. Nonempty interior means order at least three.
Simplicity and mutual disjointness are imposed together on the total multiset. -/
structure Segment (F : System G) where
  x : V
  i : V
  j : V
  y : V
  inner : List V
  long : inner ≠ []
  valid : Ordered F x i j y inner

def Segment.verts (p : Segment F) : Multiset V := {p.x} + (p.inner : Multiset V) + {p.y}

lemma Segment.ends (p : Segment F) :
    p.x ∈ p.verts ∧ p.i ∈ p.verts ∧ p.j ∈ p.verts ∧ p.y ∈ p.verts := by
  have he {u v w z : V} {T : Multiset V} (h : Run F u v w z T) :
      T ≠ 0 → v ∈ T ∧ w ∈ T := by
    intro hn
    cases h with
    | nil => exact (hn rfl).elim
    | step _ h =>
      have hm {a b c d : V} {M} (g : Run F a b c d M) : c = a ∨ c ∈ M := by
        induction g with
        | nil => exact .inl rfl
        | step _ _ ih => exact .inr (by simp;exact ih)
      have := hm h
      simp; tauto
  have h := he p.valid.run (by simpa using p.long)
  simp at h
  simp [Segment.verts,h.1,h.2]

def vertices : List (Segment F) → Multiset V
  | [] => 0
  | p::r => p.verts + vertices r

lemma length_le (R : List (Segment F)) : R.length ≤ (vertices R).card := by
  induction R with
  | nil => simp
  | cons p R ih =>
    simp only [vertices,Segment.verts,List.length_cons,Multiset.card_add,
      Multiset.card_singleton]
    omega

def Internal (H : Graph V) (p : Segment F) := H.Adj p.x p.i ∧ H.Adj p.j p.y

/-- Alternating decomposition into H-connectors and *the given ordered*
segments. Each connector includes the facing ends of its boundary edges.
The index counts only the new vertices, with multiplicity. -/
inductive Gaps (J : System H) : V → V → List (Segment F) → V → V → Multiset V → Prop
  | last {u v a b T} : Run J u v a b ({v}+{a}+T) → Gaps J u v [] a b T
  | more {u v a b T U} {p : Segment F} {R : List (Segment F)} :
      Run J u v p.x p.i ({v}+{p.x}+T) →
      Gaps J p.j p.y R a b U → Gaps J u v (p::R) a b (T+U)

lemma Gaps.run {R : List (Segment F)} (hle : H ≤ G)
    (h : Gaps (onGraph F H) a b R c d M) :
    Run F a b c d ({b}+vertices R+{c}+M) := by
  induction h with
  | last h => simpa [vertices] using ambient hle h
  | @more u v a b T U p R h _ ih =>
    convert ((ambient hle h).cat p.valid.run).cat ih using 1
    simp only [vertices,Segment.verts]
    ac_rfl

/-- For a nonempty cyclic order choose a starting segment. In the open
case the first and last are fixed, with their given orientations. -/
inductive Prescription (F : System G)
  | empty
  | ring (p : Segment F) (R : List (Segment F))
  | path (p : Segment F) (R : List (Segment F)) (q : Segment F)

namespace Prescription
def used : Prescription F → Multiset V
  | .empty => 0
  | .ring p R => p.verts + vertices R
  | .path p R q => p.verts + vertices R + q.verts

def allowed (H : Graph V) : Prescription F → Prop
  | .empty => True
  | .ring p R => Internal H p ∧ ∀ r ∈ R, Internal H r
  | .path p R q => H.Adj p.j p.y ∧ H.Adj q.x q.i ∧ ∀ r ∈ R, Internal H r

/-- The order is fixed even for the unprescribed middle segments.
The second conjunct in each case checks the concatenated traversal in G.
In the empty case an edge of H is used to root the cycle. -/
def filled (H : Graph V) : Prescription F → Multiset V → Prop
  | .empty, T => ∃ u v, H.Adj u v ∧ Run (onGraph F H) u v u v T ∧ T ≠ 0 ∧ Run F u v u v T
  | .ring p R, T => Gaps (onGraph F H) p.j p.y R p.x p.i T ∧
      Run F p.x p.i p.x p.i (p.verts + vertices R + T)
  | .path p R q, T => Gaps (onGraph F H) p.j p.y R q.x q.i T ∧
      Run F p.x p.i q.j q.y ((p.inner : Multiset V)+{p.y}+vertices R+{q.x}+
        (q.inner : Multiset V)+T)

lemma ring_ok {p : Segment F} {R : List (Segment F)} (hle : H ≤ G)
    (h : Gaps (onGraph F H) p.j p.y R p.x p.i M) : filled H (.ring p R) M := by
  refine ⟨h,?_⟩
  convert p.valid.run.cat (h.run hle) using 1
  unfold Segment.verts
  ac_rfl

lemma path_ok {p q : Segment F} {R : List (Segment F)} (hle : H ≤ G)
    (h : Gaps (onGraph F H) p.j p.y R q.x q.i M) : filled H (.path p R q) M := by
  refine ⟨h,?_⟩
  convert (p.valid.run.cat (h.run hle)).cat q.valid.run using 1
  ac_rfl
end Prescription
end Sharp.Paper
