import Sharp.Hall
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V}

structure Perfect (G : Graph V) (M : V → Finset V) where
  φ : Clone V → Clone V → ℝ
  nn : ∀ x y, 0 ≤ φ x y
  symm : ∀ x y, φ x y = φ y x
  row : ∀ x, ∑ y, φ x y = 1
  supp : ∀ x y, φ x y ≠ 0 → J G M x y

theorem toPerfect (h : Paired G M) : Nonempty (Perfect G M) := by
  obtain ⟨π,hπ⟩ := h
  let φ (x y : Clone V) : ℝ :=
    (if π x = y then 1/2 else 0) + (if π y = x then 1/2 else 0)
  refine ⟨⟨φ,?_,?_,?_,?_⟩⟩
  · intro x y
    unfold φ
    split_ifs <;> norm_num
  · intro x y
    exact add_comm _ _
  · intro x
    unfold φ
    rw [sum_add_distrib]
    have e : (∑ y, if π y = x then (1:ℝ)/2 else 0) = 1/2 := by
      simpa using Equiv.sum_comp π (fun z => if z = x then (1:ℝ)/2 else 0)
    rw [e]
    simp
    norm_num
  · intro x y hn
    by_cases h : π x = y
    · rw [← h]; exact hπ x
    by_cases h' : π y = x
    · rw [← h']; exact ⟨(hπ y).2,(hπ y).1⟩
    simp [φ,h,h'] at hn

theorem ofPerfect (P : Perfect G M) : Paired G M := by
  let T := fun x => univ.filter (J G M x)
  have hall (s : Finset (Clone V)) : s.card ≤ (s.biUnion T).card := by
    let N := s.biUnion T
    have hh (x) (hx : x ∈ s) : ∑ y ∈ N, P.φ x y = 1 := by
      rw [← P.row x]
      apply sum_subset (subset_univ _)
      intro y _ hy
      by_contra hne
      exact hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,P.supp x y hne⟩⟩)
    have h : (s.card : ℝ) ≤ N.card := by
      calc
        _ = ∑ x ∈ s, ∑ y ∈ N, P.φ x y := by
          rw [sum_congr rfl hh]; simp
        _ = ∑ y ∈ N, ∑ x ∈ s, P.φ x y := sum_comm
        _ ≤ ∑ _y ∈ N, (1:ℝ) := by
          apply sum_le_sum
          intro y _
          rw [← P.row y]
          simp_rw [P.symm _ y]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => P.nn _ _)
        _ = _ := by simp
    exact_mod_cast h
  obtain ⟨π,hπ,hT⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ),
    fun x => (mem_filter.mp (hT x)).2⟩
end Sharp