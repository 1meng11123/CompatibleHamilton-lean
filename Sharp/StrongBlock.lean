import Sharp.Construction
import Sharp.Factor
open Finset Sum
open scoped Classical
noncomputable section
namespace Sharp

def WeightedExample (n : ℕ) (d b : ℝ) := ∃ (W : Type) (_ : Fintype W), Fintype.card W = n ∧
    ∃ (G : Graph W) (D : Type) (c : Coloring W D), Dense G d ∧ Mono G c b ∧
      ¬ Nonempty (Transitions (same G c))

theorem WeightedExample.integral {n : ℕ} {d b : ℝ} (h : WeightedExample n d b) :
    ExampleAt n d b := by
  obtain ⟨W,inst,he,G,D,c,hd,hc,hn⟩ := h
  refine ⟨W,inst,he,G,D,c,hd,hc,?_⟩
  rintro ⟨H,h,h'⟩
  exact hn (factor_transitions h h')

namespace Blocks
variable {a b m r h : ℕ}

theorem weighted_block (hab : a = b+1) (hh : 2*h < m) (r : ℕ) :
    ¬ Nonempty (Transitions (same (graph (a:=a) (b:=b) r hh) (assign r hh).paint)) := by
  rintro ⟨Q⟩
  let cost (x y : V a b m) : ℝ := if charge r h x y then 1 else -1
  let cap (x : V a b m) : ℝ := 2*(capacity x:ℝ)-2
  have hc (v u w : V a b m) (he : Q.q v u w ≠ 0) :
      cost v u + cost v w ≤ cap v := by
    obtain ⟨hu,hw,hne,hbad⟩ := Q.support v u w he
    rcases v with x|y|z
    · norm_num [cost,cap,charge,own,capacity]
    · norm_num [cost,cap,charge,capacity]
    · have hn : ¬ (charge r h (inr (inr z)) u ∧ charge r h (inr (inr z)) w) := by
        rintro ⟨h1,h2⟩
        apply hbad
        exact ⟨hu,hw,hne,((assign r hh).paint_own h1).trans ((assign r hh).paint_own h2).symm⟩
      unfold cost cap
      split_ifs <;> norm_num [capacity]
      all_goals tauto
  have he (v u : V a b m) (e : (graph r hh).Adj v u) :
      0 ≤ cost v u + cost u v := by
    have hc : charge r h v u ∨ charge r h u v := by
      rcases v with x|y|z <;> rcases u with p|q|t <;>
        simp [graph,edges,charge,own] at e ⊢ <;> assumption
    unfold cost
    split_ifs <;> norm_num
    all_goals tauto
  have hi := Q.global_cost cost cap hc he
  simp [cap,V,capacity,Fintype.sum_sum_type] at hi
  rw [hab,Nat.cast_add,Nat.cast_one] at hi
  linarith

theorem weighted_parameters {d L : ℝ} {n : ℕ} (hn : a + (b+m) = n) (hab : a = b+1)
    (hr : 0 < r) (hrm : r < m) (hh : 2*h < m) (hfill : r ≤ a*r/m+2*h)
    (hd : d*n ≤ ((b+r : ℕ) : ℝ)) (hl : ((a*r/m+1+h : ℕ) : ℝ) ≤ L) :
    WeightedExample n d L := by
  have hc : Fintype.card (V a b m) = n := by simpa [V] using hn
  refine ⟨V a b m,inferInstance,hc,graph r hh,_,(assign r hh).paint,?_,?_,weighted_block hab hh r⟩
  · intro x
    rw [hc]
    exact hd.trans (Nat.cast_le.mpr (degrees hr hrm hh hfill x))
  · intro x i
    exact ((assign r hh).mono (show 1 ≤ a*r/m+1+h from (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _))
      (load hr hrm.le hh) x i).trans hl
end Blocks
end Sharp