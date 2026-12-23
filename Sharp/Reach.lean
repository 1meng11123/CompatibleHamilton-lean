import Sharp.ArcCount
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
  {u v a z w : V} {m t b : ℝ} {i : ℕ}

/-- Arcs robustly attainable even with a forbidden set chosen afterwards. -/
def reach (F : System G) (C : Finset V) (u v : V) (m : ℝ) (i : ℕ) (a z : V) :=
  G.Adj a z ∧ ∀ B : Finset V, (B.card:ℝ) + i < m → u ∈ B → v ∈ B →
    a ∉ B → z ∉ B → ∃ S : Finset V, S ⊆ C ∧ Disjoint S B ∧ z ∉ S ∧
      S.card ≤ i+1 ∧ Run F u v a z ({v} + S.val)

lemma start (h : Turn F u v a) (g : Turn F v a z) (ha : a ∈ C) :
    reach F C u v m 0 a z := by
  refine ⟨g.last,?_⟩
  intro B _ _ _ hb _
  exact ⟨{a},singleton_subset_iff.mpr ha,by simpa,by simpa using g.last.ne.symm,
    by simp,h.run.cat g.run⟩

lemma more (h : reach F C u v m i a z) : reach F C u v m (i+1) a z := by
  refine ⟨h.1,?_⟩
  intro B hb hu hv ha hz
  rw [Nat.cast_add,Nat.cast_one] at hb
  obtain ⟨S,hs,hb,hz,hc,hr⟩ := h.2 B (by linarith) hu hv ha hz
  exact ⟨S,hs,hb,hz,by omega,hr⟩

def preds (D : V → V → Prop) (F : System G) (C : Finset V) (z w : V) :=
  C.filter fun a => D a z ∧ Turn F a z w

lemma advance (hz : z ∈ C)
    (h : m ≤ ((preds (reach F C u v m i) F C z w).card:ℝ)) (e : G.Adj z w) :
    reach F C u v m (i+1) z w := by
  refine ⟨e,?_⟩
  intro B hb hu hv hzb hwb
  rw [Nat.cast_add,Nat.cast_one] at hb
  obtain ⟨a,ha,hab⟩ := avoiding (lt_of_lt_of_le (by
    linarith [cins w B,Nat.cast_nonneg (α:=ℝ) i] : ((insert w B).card:ℝ) < m) h)
  obtain ⟨_,ha,ht⟩ := mem_filter.mp ha
  obtain ⟨S,hs,hb',hz',hc,hr⟩ := ha.2 (insert w B) (by linarith [cins w B])
    (mem_insert_of_mem hu) (mem_insert_of_mem hv) hab (by simp [e.ne,hzb])
  rw [disjoint_insert_right] at hb'
  refine ⟨insert z S,insert_subset hz hs,disjoint_insert_left.mpr ⟨hzb,hb'.2⟩,
    by simp [e.ne.symm,hb'.1],by rw [card_insert_of_notMem hz'];omega,?_⟩
  rw [← cons_eq_insert z S hz',cons_val,← Multiset.singleton_add,add_comm ({z}:Multiset V),
    ← add_assoc]
  exact hr.cat ht.run

def level (D : V → V → Prop) (C : Finset V) (t : ℝ) :=
  C.filter fun z => t ≤ deg (flip D) C z

lemma level_sub {D : V → V → Prop} : level D C t ⊆ C := filter_subset _ _
lemma inc : level (reach F C u v m i) C t ⊆ level (reach F C u v m (i+1)) C t := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,he.trans (Nat.cast_le.mpr (card_le_card ?_))⟩
  intro y hy
  exact mem_filter.mpr ⟨(mem_filter.mp hy).1,more (mem_filter.mp hy).2⟩

variable [Fintype V]

lemma missing (hb : BoundedAt F b) (hz : z ∈ C)
    (ht : t ≤ deg (flip (reach F C u v m i)) C z)
    (hm : m*C.card ≤ t*t) (ht' : 0 < t) (h1 : 1 ≤ t) :
    deg G.Adj C z ≤ deg (reach F C u v m (i+1)) C z + b + 2*t := by
  let D := reach F C u v m i
  let E := reach F C u v m (i+1)
  let A := C.filter (flip D z)
  let W := C.filter fun w => G.Adj z w ∧ ¬ E z w
  let r (a w : V) := Turn F a z w
  have high : count r A W ≤ W.card*m := by
    rw [swap]
    apply cap
    intro w hw
    obtain ⟨_,he,hn⟩ := mem_filter.mp hw
    apply le_of_not_ge
    intro hw'
    apply hn
    apply advance hz _ he
    apply hw'.trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨ha,hg⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,hg⟩
  have low : A.card * ((W.card:ℝ)-b-1) ≤ count r A W := by
    apply row
    intro a ha
    have he : D a z := (mem_filter.mp ha).2
    have eq : W.filter (G.Adj z) = W := filter_true_of_mem (fun _ hw => (mem_filter.mp hw).2.1)
    have h := choices (A:=W) hb he.1.symm
    unfold deg at h
    rw [eq] at h
    exact h
  have hw : (W.card:ℝ) ≤ C.card := castle (filter_subset _ _)
  have htA : t ≤ (A.card:ℝ) := ht
  have hm0 : 0 ≤ m ∨ m < 0 := le_or_gt _ _
  have hx : (W.card:ℝ)*m ≤ t*A.card := by
    rcases hm0 with h|h
    · nlinarith [mul_le_mul_of_nonneg_right hw h,mul_le_mul_of_nonneg_left htA ht'.le]
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le).trans (by positivity)
  have hw' : (W.card:ℝ) ≤ b+2*t := by
    apply le_of_mul_le_mul_left _ (ht'.trans_le htA)
    linarith only [low,high,hx,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) A.card)]
  have hs : C.filter (G.Adj z) ⊆ C.filter (E z) ∪ W := by
    intro w hw
    simp only [mem_filter,mem_union,W] at *
    tauto
  have hh := (castle hs).trans (cunion _ _)
  change ((C.filter (G.Adj z)).card:ℝ) ≤ ((C.filter (E z)).card:ℝ) + b + 2*t
  linarith only [hh,hw']

lemma complete (hb : BoundedAt F b) (hz : z ∈ C)
    (ht : b+t ≤ deg (flip (reach F C u v m i)) C z)
    (hm : m+1 ≤ t) (e : G.Adj z w) :
    reach F C u v m (i+1) z w := by
  apply advance hz _ e
  let D := reach F C u v m i
  have hs : C.filter (flip D z) ⊆ preds D F C z w ∪ univ.filter (F.bad z w) ∪ {w} := by
    intro a ha
    obtain ⟨hc,hd⟩ := mem_filter.mp ha
    change D a z at hd
    by_cases h : a = w
    · exact mem_union_right _ (mem_singleton.mpr h)
    by_cases g : F.bad z w a
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hc,hd,hd.1,e,h,fun h => g (F.symm h)⟩))
  have hi := diff_bound hs
  rw [card_singleton,Nat.cast_one] at hi
  change b+t ≤ ((C.filter (flip D z)).card:ℝ) at ht
  change m ≤ ((preds D F C z w).card:ℝ)
  linarith [hb _ _ e]
end Sharp.Link