import Sharp.Criterion
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G H : Graph V} {F : System G}

theorem factor_transitions (h : Factor G H) (hc : Compatible F H) :
    Nonempty (Transitions F) := by
  let q (v u w : V) : ℝ := if H.Adj v u ∧ H.Adj v w ∧ u ≠ w then 1 else 0
  have ht (v u : V) : ∑ w, q v u w = if H.Adj v u then 1 else 0 := by
    by_cases he : H.Adj v u
    · have heq : univ.filter (fun w => H.Adj v w ∧ u ≠ w) = (nb H v).erase u := by
        ext w
        simp [ne_comm,and_comm]
      simp only [q,he,true_and,if_true,sum_boole,heq,card_erase_of_mem (mem_nb.mpr he),h.2]
      norm_num
    · simp [q,he]
  refine ⟨⟨q,?_,?_,?_,?_,?_⟩⟩
  · intro v u w; unfold q; split <;> norm_num
  · intro v u w
    unfold q
    simp [ne_comm,and_left_comm]
  · intro v u w hw
    unfold q at hw
    split at hw
    · next he => exact ⟨h.1 he.1,h.1 he.2.1,he.2.2,hc v u w he.1 he.2.1⟩
    · contradiction
  · intro v
    simp only [ht,sum_boole]
    change ((nb H v).card:ℝ) = 2
    rw [h.2];norm_num
  · intro v u
    rw [ht,ht]
    simp only [SimpleGraph.adj_comm]
theorem Hamilton.transitions (h : Hamilton F) : Nonempty (Transitions F) := by
  obtain ⟨H,hH,_,hc⟩ := h
  exact factor_transitions hH hc
end Sharp