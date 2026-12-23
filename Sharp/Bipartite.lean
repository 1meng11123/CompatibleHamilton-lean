import Sharp.Cross
import Sharp.Packing
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Cross
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V}
    {m : ℕ} {L R : Finset V}

def side (s : Finset (Clone V)) (L : Finset V) (i : Bool) :=
  L.filter (fun v => (v,i) ∈ s)

def base (s : Finset (Clone V)) (L : Finset V) := side s L false ∪ side s L true

lemma side_total (h : Disjoint L R) (hc : L ∪ R = univ) (s : Finset (Clone V)) :
    s.card ≤ (side s L false).card + (base s L).card +
      ((side s R false).card + (base s R).card) := by
  have e (i : Bool) : (side s L i).card + (side s R i).card =
      ∑ x : V, if (x,i) ∈ s then (1:ℕ) else 0 := by
    rw [← hc,sum_union h]
    simp [side]
  have hh : s.card = ∑ x : Clone V, if x ∈ s then (1:ℕ) else 0 := by simp
  rw [Fintype.sum_prod_type] at hh
  simp only [Fintype.sum_bool,sum_add_distrib,← e] at hh
  have aux (L : Finset V) : (side s L true).card ≤ (base s L).card :=
    card_le_card subset_union_right
  have := aux L
  have := aux R
  omega

omit [Fintype V] in
lemma side_base (s : Finset (Clone V)) (L : Finset V) : base s L ⊆ L :=
  union_subset (filter_subset _ _) (filter_subset _ _)

omit [Fintype V] in
lemma pick_side (s : Finset (Clone V)) {x y : V} (hx : x ∈ base s L)
    (he : G.Adj x y) (hp : ¬(x ∉ side s L false ∧ y ∈ M x)) :
    ∃ i, (x,i) ∈ s ∧ allowed G M (x,i) y := by
  by_cases h : x ∈ side s L false
  · exact ⟨false,(mem_filter.mp h).2,he,Or.inl rfl⟩
  exact ⟨true,(mem_filter.mp ((mem_union.mp hx).resolve_left h)).2,he,
    Or.inr (fun hy => hp ⟨h,hy⟩)⟩

omit [Fintype V] in
lemma sides_blocked {s t : Finset (Clone V)}
    (hn : ∀ x ∈ s, ∀ y ∈ t, ¬ J G M x y) (L R : Finset V) :
    Blocked G M (side s L false) (base s L) (side t R false) (base t R) := by
  intro x hx y hy e
  by_contra! hf
  obtain ⟨i,hi,h1⟩ := pick_side (M:=M) s hx e (fun h => hf.1 h.1 h.2)
  obtain ⟨j,hj,h2⟩ := pick_side (M:=M) t hy e.symm (fun h => hf.2 h.1 h.2)
  exact hn _ hi _ hj ⟨h1,h2⟩

theorem balanced_pair (h : Disjoint L R) (hc : L ∪ R = univ)
    (hpos : 0 < m) (hl : L.card = m) (hr : R.card = m)
    (ha : Across G L R m) (ha' : Across G R L m)
    (hm : ∀ v, ((M v).card:ℝ) ≤ 41/100*m) : Paired G M := by
  let T := fun x => univ.filter (J G M x)
  have hall (s : Finset (Clone V)) : s.card ≤ (s.biUnion T).card := by
    let t := univ \ s.biUnion T
    have ht : ∀ x ∈ s, ∀ y ∈ t, ¬ J G M x y := by
      intro x hx y hy e
      exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    have h1 := cross_bound hpos hl hr ha ha' hm subset_union_left (side_base s L)
      subset_union_left (side_base t R) (sides_blocked ht L R)
    have h2 := cross_bound hpos hr hl ha' ha hm subset_union_left (side_base s R)
      subset_union_left (side_base t L) (sides_blocked ht R L)
    have he : Fintype.card V = m+m := by
      rw [← card_univ,← hc,card_union_of_disjoint h,hl,hr]
    have he' : t.card = (m+m)*2-(s.biUnion T).card := by
      unfold t
      rw [card_sdiff_of_subset (subset_univ _),card_univ]
      simp [Clone,he]
    have hs := side_total h hc s
    have ht' := side_total h hc t
    unfold base at hs ht'
    omega
  obtain ⟨π,hπ,hT⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ),
    fun x => (mem_filter.mp (hT x)).2⟩

theorem balanced_fractional (h : Disjoint L R) (hc : L ∪ R = univ)
    (hpos : 200 ≤ m) (hl : L.card = m) (hr : R.card = m)
    (ha : Across G L R m) (ha' : Across G R L m)
    {F : System G} (hb : BoundedAt F (405/1000*m)) : Nonempty (Transitions F) := by
  have hg {X Y : Finset V} (he : Y.card = m) (a : Across G X Y m) (x : V) (hx : x ∈ X) :
      (nb G x).Nonempty := by
    by_contra! hn
    have ht := a x hx
    have hm' : (200:ℝ) ≤ m := by exact_mod_cast hpos
    simp [hn,he] at ht
    linarith
  apply transitions
  apply balanced_of_pairing F hb
  · intro v
    rcases mem_union.mp (hc.symm ▸ (mem_univ v) : v ∈ L ∪ R) with e|e
    · exact hg hr ha v e
    · exact hg hl ha' v e
  intro M _ hm
  apply balanced_pair h hc (by omega) hl hr ha ha'
  intro v
  have hm' : (200:ℝ) ≤ m := by exact_mod_cast hpos
  linarith [hm v]
end Sharp.Cross