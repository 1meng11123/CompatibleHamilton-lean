import Sharp.Table
import Sharp.Dual

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V}

def bit (M : V → Finset V) (v u : V) : ℤ := if u ∈ M v then 1 else 0

def Legal (G : Graph V) (M : V → Finset V) (k : V → Tag) :=
  ∀ v u, G.Adj v u → 0 ≤ (k v).price (bit M v u) + (k u).price (bit M u v)

/-- A deficient Hall set S gives scores 1_{N(S)} - 1_S.
Sorting within each pair weakens the edge constraints only at marked ends. -/
theorem hall_tags (h : ¬ Paired G M) :
    ∃ k : V → Tag, Legal G M k ∧ ∑ x, (k x).W < 0 := by
  let T := fun x => univ.filter (J G M x)
  have hn : ¬ ∀ s : Finset (Clone V), s.card ≤ (s.biUnion T).card := by
    intro hall
    obtain ⟨π,hπ,hT⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
    exact h ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ),
      fun x => (mem_filter.mp (hT x)).2⟩
  push Not at hn
  obtain ⟨s,hs⟩ := hn
  let N := s.biUnion T
  let w (x : Clone V) : ℤ := (if x ∈ N then 1 else 0) - (if x ∈ s then 1 else 0)
  have bw (x : Clone V) : -1 ≤ w x ∧ w x ≤ 1 := by unfold w; split_ifs <;> norm_num
  let k (v : V) : Tag :=
    ⟨max (w (v,false)) (w (v,true)),min (w (v,false)) (w (v,true)),
     max_le (bw _).2 (bw _).2, le_min (bw _).1 (bw _).1,
     (min_le_left _ _).trans (le_max_left _ _)⟩
  have edge (x y : Clone V) (e : J G M x y) : 0 ≤ w x + w y := by
    have ex (hx : x ∈ s) : y ∈ N := mem_biUnion.mpr
      ⟨x,hx,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    have ey (hy : y ∈ s) : x ∈ N := mem_biUnion.mpr
      ⟨y,hy,mem_filter.mpr ⟨mem_univ _,⟨e.2,e.1⟩⟩⟩
    unfold w
    split_ifs <;> norm_num
    all_goals tauto
  have pick (v u : V) (e : G.Adj v u) :
      ∃ i : Bool, allowed G M (v,i) u ∧ w (v,i) ≤ (k v).price (bit M v u) := by
    by_cases hu : u ∈ M v
    · refine ⟨false,⟨e,Or.inl rfl⟩,?_⟩
      simp [Tag.price,bit,hu,k]
    rcases le_total (w (v,false)) (w (v,true)) with hh|hh
    · exact ⟨false,⟨e,Or.inl rfl⟩,by simp [Tag.price,bit,hu,k,hh]⟩
    · exact ⟨true,⟨e,Or.inr hu⟩,by simp [Tag.price,bit,hu,k,hh]⟩
  refine ⟨k,?_,?_⟩
  · intro v u e
    obtain ⟨i,hi,hw⟩ := pick v u e
    obtain ⟨j,hj,hw'⟩ := pick u v e.symm
    exact (edge (v,i) (u,j) ⟨hi,hj⟩).trans (add_le_add hw hw')
  · have hw : ∑ x, w x < 0 := by
      simp only [w,sum_sub_distrib,sum_boole,filter_mem_eq_inter,univ_inter]
      change (N.card : ℤ) - s.card < 0
      exact sub_neg.mpr (by exact_mod_cast hs)
    rw [Fintype.sum_prod_type] at hw
    simp only [Fintype.sum_bool] at hw
    simpa only [Tag.W,k,max_add_min, add_comm] using hw

end Sharp