import Sharp.Smooth
open Finset
open scoped Classical
noncomputable section
namespace Sharp

variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S : Finset V} {C b η : ℝ}

/-- Full mass on the active set, with a uniform bound before any log relaxation. -/
structure Pool (F : System G) (S : Finset V) (C : ℝ) extends PartialQ F where
  full : ∀ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, q v u w = 2
  cap : ∀ v u w, q v u w ≤ C/(S.card:ℝ)^2
  balance : ∀ v u, ∑ w ∈ S, q v u w = ∑ w ∈ S, q u v w

theorem pool_of_stability (ht : 0 < η*S.card) (hb : BoundedAt F b)
    (hs : StableFractional G S b (η*S.card)) : Nonempty (Pool F S (4/η^2)) := by
  obtain ⟨Q⟩ := smooth ht hb hs
  have row (v u : V) : ∑ w ∈ S, Q.q v u w = ∑ w, Q.q v u w := by
    apply sum_subset (subset_univ _)
    intro w _ hw
    by_contra h
    exact hw (Q.onS v u w h).2.2
  refine ⟨⟨Q.toPartialQ,?_,?_,?_⟩⟩
  · intro v hv
    simp only [row]
    have ht := Q.mass v
    rw [if_pos hv,one_mul] at ht
    rw [← ht]
    apply sum_subset (subset_univ _)
    intro u _ hu
    apply sum_eq_zero
    intro w _
    by_contra h
    exact hu (Q.onS v u w h).2.1
  · intro v u w
    apply le_trans (Q.cap v u w)
    exact le_of_eq (by ring)
  · intro v u
    rw [row,row]
    exact Q.agree v u

namespace Pool
variable (Q : Pool F S C)

def weight (u v : V) := ∑ w ∈ S, Q.q v u w

lemma wn (u v : V) : 0 ≤ Q.weight u v := sum_nonneg fun _ _ => Q.nn _ _ _
lemma ws (u v : V) : Q.weight u v = Q.weight v u := Q.balance _ _
lemma column (v : V) (hv : v ∈ S) : ∑ u ∈ S, Q.weight u v = 2 := Q.full v hv
lemma row (u : V) (hu : u ∈ S) : ∑ v ∈ S, Q.weight u v = 2 := by
  rw [sum_congr rfl (fun v _ => Q.ws u v)]
  exact Q.column _ hu

/-- Expected remaining cost, with a penalty that pays for all blocked choices. -/
def loss (c : V → ℝ) (p : ℝ) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | j+1, u, v =>
    ((∑ w ∈ S, Q.q v u w * (c w + loss c p j v w)) + p) / Q.weight u v

variable {c : V → ℝ} {p : ℝ}

lemma loss_nn (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 ≤ p) (j : ℕ) (u v : V) :
    0 ≤ Q.loss c p j u v := by
  induction j generalizing u v with
  | zero => exact le_rfl
  | succ j ih =>
    rw [loss]
    exact div_nonneg (add_nonneg (sum_nonneg fun w hw =>
      mul_nonneg (Q.nn _ _ _) (add_nonneg (hc w hw) (ih v w))) hp) (Q.wn _ _)

lemma loss_total (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 ≤ p) (j : ℕ) :
    ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * Q.loss c p j u v ≤
    j * (2*(∑ v ∈ S, c v)+(S.card:ℝ)^2*p) := by
  induction j with
  | zero => simp [loss]
  | succ j ih =>
    let f (v w : V) := c w + Q.loss c p j v w
    have h (u v : V) : Q.weight u v * Q.loss c p (j+1) u v ≤
        (∑ w ∈ S, Q.q v u w * f v w) + p := by
      rw [loss]
      by_cases e : Q.weight u v = 0
      · rw [e,zero_mul]
        exact add_nonneg (sum_nonneg fun w hw => mul_nonneg (Q.nn _ _ _)
          (add_nonneg (hc w hw) (Q.loss_nn hc hp j v w))) hp
      · rw [mul_div_cancel₀ _ e]
    have eq (v : V) : ∑ u ∈ S, ∑ w ∈ S, Q.q v u w * f v w =
        ∑ w ∈ S, Q.weight v w * f v w := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [← sum_mul,Q.ws v w]
      exact congrArg (· * f v w) (sum_congr rfl fun u _ => Q.symm v u w)
    have ec : ∑ v ∈ S, ∑ w ∈ S, Q.weight v w * c w = 2 * ∑ w ∈ S, c w := by
      rw [sum_comm,mul_sum]
      exact sum_congr rfl fun w hw => by rw [← sum_mul,Q.column w hw]
    apply (sum_le_sum (s:=S) fun u _ => sum_le_sum (s:=S) fun v _ => h u v).trans
    rw [sum_comm]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,eq]
    simp only [f,mul_add,sum_add_distrib,ec,Nat.cast_add,Nat.cast_one]
    linarith

theorem start {K : ℕ} (hn : (0:ℝ) < S.card) (hc : ∀ v ∈ S, 0 ≤ c v)
    (hp : 0 ≤ p) (hk : 1 ≤ K) (hsmall : (K:ℝ)*S.card*p < 2)
    {a : ℝ} (ha : ∑ v ∈ S, c v = a*S.card) :
    ∃ u ∈ S, ∃ v ∈ S, 0 < Q.weight u v ∧
      c v + Q.loss c p (K-1) u v < K*(a+1) := by
  by_contra! h
  have h1 : ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * ((K:ℝ)*(a+1)) ≤
      ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * (c v + Q.loss c p (K-1) u v) := by
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    rcases (Q.wn u v).eq_or_lt with e|e
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (h u hu v hv e) e.le
  have h2 (f : V → ℝ) : ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * f v = 2 * ∑ v ∈ S, f v := by
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun v hv => by rw [← sum_mul,Q.column v hv]
  simp only [mul_add (Q.weight _ _) (c _) _,sum_add_distrib] at h1
  rw [h2 (fun _ => (K:ℝ)*(a+1)),h2 c,ha,sum_const,nsmul_eq_mul] at h1
  have h3 := Q.loss_total hc hp (K-1)
  rw [Nat.cast_sub hk,Nat.cast_one,ha] at h3
  linarith only [h1,h3,mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ K by exact_mod_cast hk) hn.le,mul_lt_mul_of_pos_left hsmall hn,
    mul_nonneg (sq_nonneg (S.card:ℝ)) hp]

end Pool
end Sharp