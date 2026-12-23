import Five
import Mathlib.Combinatorics.SimpleGraph.Subgraph
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link
variable {V : Type} {G H : Graph V} {F : System G} {a b c d x y : V}
    {M : Multiset V} {L K : List V}

/-- The representation of H in Lemma 5.2 includes every ordinary
Mathlib subgraph, including a non-induced one with isolated vertices. -/
theorem host_of_subgraph [Fintype V] (H : G.Subgraph) :
    Host H.spanningCoe G H.verts.toFinset :=
  ⟨H.spanningCoe_le, fun _ _ e => Set.mem_toFinset.mpr (H.edge_vert e)⟩

theorem sequence_of_run (h : Run F a b c d M) :
    ∃ L : List V, Ordered F a b c d L ∧ (L : Multiset V) = M := by
  induction h with
  | nil => exact ⟨[],.nil _ _,rfl⟩
  | @step u v w i j T e _ ih =>
    obtain ⟨l,h,rfl⟩ := ih
    exact ⟨v::l,.step e h,by rw [Multiset.singleton_add];rfl⟩

lemma Ordered.cat (h : Ordered F a b c d L) (g : Ordered F c d x y K) :
    Ordered F a b x y (L++K) := by
  induction h with
  | nil => exact g
  | step e _ ih => exact .step e (ih g)

lemma Ordered.lift (hle : H ≤ G) (h : Ordered (onGraph F H) a b c d L) :
    Ordered F a b c d L := by
  induction h with
  | nil => exact .nil _ _
  | step t _ ih =>
    exact .step ⟨hle t.first,hle t.last,t.ne,fun h => t.ok ⟨t.first.symm,t.last,h⟩⟩ ih

/-- A list decomposition which literally inserts the given inner lists,
unmodified and in order, between connectors in H. -/
inductive Splices (J : System H) : V → V → List (Segment F) → V → V → List V → Prop
  | last {u v i j L} : Ordered J u v i j L → Splices J u v [] i j L
  | more {u v i j L T} {p : Segment F} {R : List (Segment F)} :
      Ordered J u v p.x p.i L → Splices J p.j p.y R i j T →
      Splices J u v (p::R) i j (L ++ p.inner ++ T)

theorem ordered_gaps {R : List (Segment F)} (hle : H ≤ G)
    (h : Gaps (onGraph F H) a b R c d M) :
    ∃ L : List V, Splices (onGraph F H) a b R c d L ∧
      Ordered F a b c d L ∧ (L : Multiset V) = {b}+vertices R+{c}+M := by
  induction h with
  | last h =>
    obtain ⟨l,h,he⟩ := sequence_of_run h
    exact ⟨l,.last h,h.lift hle,by simpa [vertices] using he⟩
  | @more u v i j T U p R h _ ih =>
    obtain ⟨l,h,he⟩ := sequence_of_run h
    obtain ⟨k,hk,ho,eq⟩ := ih
    refine ⟨_,.more h hk,((h.lift hle).cat p.valid).cat ho,?_⟩
    rw [← Multiset.coe_add,← Multiset.coe_add,he,eq,vertices,Segment.verts]
    ac_rfl

/-- Check the literal simple ordered path and its edge length in Lemma 5.1. -/
theorem simple_join {u v x y : V} {T S : Finset V}
    (e : G.Adj u v) (g : G.Adj x y)
    (hd : Disjoint ({u,v} : Finset V) {x,y}) (hs : Disjoint S {u,v,x,y})
    (ht : Disjoint T (S ∪ {u,v,x,y})) (h : Run F u v y x ({v}+{y}+T.val)) :
    ∃ L : List V, Ordered F u v y x L ∧ (u::(L++[x])).Nodup ∧
      (∀ z ∈ u::(L++[x]), z ∉ S) ∧ (u::(L++[x])).length = T.card + 4 := by
  obtain ⟨l,ho,he⟩ := sequence_of_run h
  let A : Finset V := {u,v,x,y}
  have ht' : Disjoint A T := (disjoint_union_right.mp ht).2.symm
  have hd' : Disjoint (A ∪ T) S := disjoint_union_left.mpr
    ⟨hs.symm,(disjoint_union_right.mp ht).1⟩
  have hu : u ∉ ({v,x,y} : Finset V) := by
    rw [mem_insert];exact fun hv => hv.elim e.ne (disjoint_left.mp hd (by simp))
  have hv : v ∉ ({x,y} : Finset V) := disjoint_left.mp hd (by simp)
  have eq : ((u::(l++[x]) : List V) : Multiset V) = (A ∪ T).val := by
    rw [combine ht',show A = insert u {v,x,y} from rfl,put hu,put hv,
      put (by simp [g.ne] : x ∉ ({y} : Finset V)),← Multiset.cons_coe,
      ← Multiset.singleton_add,← Multiset.coe_add,he,Multiset.coe_singleton]
    change _ = ({u}+({v}+({x}+{y})))+T.val
    ac_rfl
  refine ⟨l,ho,Multiset.coe_nodup.mp (eq.symm ▸ (A ∪ T).nodup),?_,?_⟩
  · intro z hz
    apply disjoint_left.mp hd'
    change z ∈ (A ∪ T).val
    rw [← eq];simpa using hz
  · have hl := congrArg Multiset.card he
    simp at hl
    simp;omega

end Sharp.Paper
open Sharp.Paper
#check clone_normal
#check clone_robust
#check walk
#check sample
#check Sharp.Paper.join
#check absorb
#print axioms clone_normal
#print axioms clone_robust
#print axioms walk
#print axioms sample
#print axioms Sharp.Paper.join
#print axioms absorb
#print axioms host_of_subgraph
#print axioms ordered_gaps
#print axioms simple_join
#print Sharp.Paper.hypergeometric
#print Sharp.PSou_2_2
