import Sharp.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

namespace Sharp
/-- Rows of Table 1. The pair of integer scores is sorted. -/
structure Tag where
  hi : ℤ
  lo : ℤ
  h1 : hi ≤ 1
  h2 : -1 ≤ lo
  h3 : lo ≤ hi

namespace Tag
variable (x y : Tag)
def P : ℤ := if x.lo = -1 then 1 else 0
def R : ℤ := if x.lo = -1 ∧ x.hi ≤ 0 then 1 else 0
def A : ℤ := if x.hi = -1 then 1 else 0
def E : ℤ := if x.lo = 1 then 1 else 0
def W := x.hi + x.lo
def cP := 2*x.P - 2*x.E + x.W
def cR := x.R + 1 - 3*x.E + x.W
def price (i : ℤ) := if i = 1 then x.hi else x.lo

theorem local_bounds : 0 ≤ x.A ∧ x.A ≤ x.R ∧ x.R ≤ x.P ∧ x.P+x.E ≤ 1 ∧
    0 ≤ x.E ∧ 2*x.E ≤ x.A+x.R+x.W ∧ 0 ≤ x.cP ∧ 0 ≤ x.cR := by
  have := x.h1
  have := x.h2
  have := x.h3
  unfold cP cR W A R P E
  split_ifs <;> omega

theorem forbid (h : 0 ≤ x.hi+y.hi) (ha : x.A = 1) : y.R = 0 := by
  unfold A at ha
  unfold R
  split_ifs at * <;> omega

set_option maxHeartbeats 2000000 in
theorem marks {i j : ℤ} (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1)
    (h : 0 ≤ x.price i + y.price j) :
    (x.P*(1-y.E)+y.P*(1-x.E) ≤ x.cP*i + y.cP*j) ∧
    (x.R*(1-y.E)+y.R*(1-x.E) ≤ x.cR*i + y.cR*j) := by
  have aux (z : Tag) : (z.hi,z.lo) = (-1,-1) ∨ (z.hi,z.lo) = (0,-1) ∨
      (z.hi,z.lo) = (1,-1) ∨ (z.hi,z.lo) = (1,0) ∨ (z.hi,z.lo) = (1,1) ∨
      (z.hi,z.lo) = (0,0) := by
    have := z.h1
    have := z.h2
    have := z.h3
    simp only [Prod.mk.injEq]
    omega
  have hx := aux x
  have hy := aux y
  simp only [Prod.mk.injEq] at hx hy
  unfold price at h
  unfold cP cR W P R E
  rcases hx with hx|hx|hx|hx|hx|hx <;>
    rcases hy with hy|hy|hy|hy|hy|hy <;>
    simp only [hx.1,hx.2,hy.1,hy.2] at h ⊢ <;>
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> revert h <;> decide

end Tag
end Sharp