import Sharp.Transitions

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}

/-- Subprobability at each vertex as in eq:mass. -/
structure PartialQ (F : System G) where
  q : V → V → V → ℝ
  nn : ∀ v u w, 0 ≤ q v u w
  symm : ∀ v u w, q v u w = q v w u
  supp : ∀ v u w, q v u w ≠ 0 → G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w
  bound : ∀ v, ∑ u, ∑ w, q v u w ≤ 2
  agree : ∀ v u, ∑ w, q v u w = ∑ w, q u v w

def Transitions.partialQ (Q : Transitions F) : PartialQ F :=
  ⟨Q.q,Q.nonneg,Q.symm,Q.support,fun v => (Q.total v).le,Q.agree⟩

namespace PartialQ
variable (Q : PartialQ F)
def x (v u : V) := ∑ w, Q.q v u w
def a (v : V) := (∑ u, Q.x v u)/2
def Z := ∑ v, Q.a v
def initial (u v : V) := Q.x u v / (2*Q.Z)
def step (u v w : V) := Q.q v u w / Q.x u v

lemma x_nn (u v : V) : 0 ≤ Q.x u v := sum_nonneg fun _ _ => Q.nn _ _ _
lemma x_symm (u v : V) : Q.x u v = Q.x v u := Q.agree u v
lemma a_bounds (v : V) : 0 ≤ Q.a v ∧ Q.a v ≤ 1 := by
  unfold a
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => Q.x_nn _ _) (by norm_num)
  · have h : ∑ u, Q.x v u ≤ 2 := Q.bound v
    linarith
lemma initial_nn (u v : V) : 0 ≤ Q.initial u v :=
  div_nonneg (Q.x_nn u v) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => (Q.a_bounds _).1))
private lemma collect (f : V → ℝ) (c : ℝ) : ∑ i, f i/c = (∑ i, f i)/c := by
  simp only [div_eq_mul_inv, sum_mul]

lemma initial_mass (hz : 0 < Q.Z) : ∑ u, ∑ v, Q.initial u v = 1 := by
  have he : ∑ u, ∑ v, Q.x u v = 2*Q.Z := by unfold Z a; rw [collect]; ring
  simp only [initial,collect,he,div_self (show 2*Q.Z ≠ 0 by positivity)]
lemma vertex (v : V) : ∑ u, Q.initial u v = Q.a v/Q.Z := by
  simp only [initial,collect,a]
  rw [sum_congr rfl (fun u _ => Q.x_symm u v)]
  ring
lemma step_nn (u v w : V) : 0 ≤ Q.step u v w := div_nonneg (Q.nn _ _ _) (Q.x_nn _ _)
lemma step_mass (u v : V) (h : 0 < Q.x u v) : ∑ w, Q.step u v w = 1 := by
  unfold step
  rw [collect,Q.agree v u]
  exact div_self h.ne'
lemma step_valid {u v w : V} (h : 0 < Q.step u v w) :
    G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w := by
  apply Q.supp
  intro e
  simp [step,e] at h

lemma joint (u v w : V) :
    Q.initial u v * Q.step u v w = Q.q v u w / (2*Q.Z) := by
  unfold initial step
  by_cases he : Q.x u v = 0
  · have h : Q.q v u w ≤ Q.x v u :=
      single_le_sum (f:=Q.q v u) (fun j _ => Q.nn v u j) (mem_univ w)
    rw [Q.x_symm v u,he] at h
    simp [he, le_antisymm h (Q.nn v u w)]
  rw [div_mul_div_comm,mul_comm (Q.x u v),mul_div_mul_right _ _ he]

/-- main.tex 489–497. Zero-marginal states contribute zero. -/
theorem stationary (v w : V) :
    ∑ u, Q.initial u v * Q.step u v w = Q.initial v w := by
  simp only [Q.joint,collect]
  unfold initial x
  exact congrArg (· / (2*Q.Z)) (sum_congr rfl fun u _ => Q.symm v u w)

lemma step_bound {u v w : V} {s b : ℝ} (hs : 0 < s) (h : s ≤ Q.x u v)
    (hq : Q.q v u w ≤ b) : Q.step u v w ≤ b/s :=
  div_le_div₀ ((Q.nn _ _ _).trans hq) hq hs h
end PartialQ
end Sharp