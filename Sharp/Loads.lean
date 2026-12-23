import Sharp.Join
import Mathlib.Analysis.SpecificLimits.Normed
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V I J : Type} {cap : I → ℕ} {P : I → Prop} {load : I → Multiset V → Prop}
  {i : ℕ} {S : Multiset V}

def bump (cap : I → ℕ) (P : I → Prop) (r : I) := if P r then cap r+1 else cap r

/-- At position i the record has at least i+1 available switches. -/
inductive Fits (load : I → Multiset V → Prop) (cap : I → ℕ) : ℕ → Multiset V → Prop
  | nil (i : ℕ) : Fits load cap i 0
  | cons {r : I} {i : ℕ} {A B : Multiset V} : load r A → i < cap r → Fits load cap (i+1) B →
      Fits load cap i (A+B)

lemma shift (h : Fits load (bump cap P) i S) (hi : 0 < i) : Fits load cap (i-1) S := by
  induction h with
  | nil => exact .nil _
  | @cons r i A B hl hc _ ih =>
    refine .cons hl ?_ ?_
    · unfold bump at hc;split at hc <;> omega
    · rw [Nat.sub_add_cancel hi]
      exact ih (by omega)

lemma peel (h : Fits load (bump cap P) i S) :
    Fits load cap i S ∨ ∃ r A B, P r ∧ load r A ∧ Fits load cap i B ∧ S = A+B := by
  induction h with
  | nil => exact Or.inl (.nil _)
  | @cons r i A B hl hc ht ih =>
    by_cases h : i < cap r
    · rcases ih with he|⟨q,X,Y,hq,hx,hy,rfl⟩
      · exact Or.inl (.cons hl h he)
      exact Or.inr ⟨q,X,A+Y,hq,hx,.cons hl h hy,by ac_rfl⟩
    · have hp : P r := by by_contra hn;simp [bump,hn,h] at hc
      exact Or.inr ⟨r,A,B,hp,hl,shift ht (by omega),rfl⟩

def massAt (w : I → ℝ) (R : Finset I) := ∑ r ∈ R, w r

lemma average {w : I → ℝ} {R : Finset I} {A : Finset J} {p : I → J → Prop} {δ : ℝ}
    (hw : ∀ r, 0 < w r) (hR : R.Nonempty) (hδ : 0 < δ)
    (hA : A.Nonempty)
    (h : ∀ r ∈ R, δ*A.card ≤ ((A.filter (p r)).card:ℝ)) :
    ∃ a ∈ A, (R.filter (fun r => p r a)).Nonempty ∧
      δ * massAt w R ≤ massAt w (R.filter fun r => p r a) := by
  let f (a : J) := massAt w (R.filter fun r => p r a)
  obtain ⟨a,ha,hm⟩ := exists_max_image A f hA
  have hsum : A.card * (δ * massAt w R) ≤ ∑ a ∈ A, f a := by
    simp only [f,massAt,sum_filter]
    rw [sum_comm,← mul_assoc,mul_sum]
    apply sum_le_sum
    intro r hr
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (h r hr) (hw r).le
  have he : δ*massAt w R ≤ f a := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hA) : (0:ℝ) < A.card)
    exact hsum.trans (by simpa using sum_le_sum hm)
  refine ⟨a,ha,?_,he⟩
  have hp : 0 < f a := lt_of_lt_of_le (mul_pos hδ (sum_pos (fun r _ => hw r) hR)) he
  by_contra! hn
  simp [f,massAt,hn] at hp

def wt (cap : I → ℕ) (r : I) : ℝ := (1/2:ℝ)^cap r
lemma wt_pos (r : I) : 0 < wt cap r := by unfold wt;positivity

lemma contract {R : Finset I} {δ : ℝ}
    (h : δ*massAt (wt cap) R ≤ massAt (wt cap) (R.filter P)) :
    massAt (wt (bump cap P)) R ≤ (1-δ/2)*massAt (wt cap) R := by
  have he : massAt (wt (bump cap P)) R =
      massAt (wt cap) R - massAt (wt cap) (R.filter P)/2 := by
    simp only [massAt,sum_filter,div_eq_mul_inv,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    by_cases hr : P r <;> simp [wt,bump,hr,pow_succ]
    ring
  linarith

lemma rounds {δ cost limit : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hc : 0 < cost) (hl : 0 < limit) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ k : ℕ, k*cost ≤ limit*n ∧ ∀ m : ℕ,
        (1/2:ℝ)^m ≤ (1-δ/2)^k * (2*(n:ℝ)^4) → β*n ≤ m := by
  let a := 1-δ/2
  have ha : 0 < a := by unfold a;linarith
  obtain ⟨K,hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha.le
    (show a < 1 by unfold a;linarith)).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists
  have hk : 0 < K := Nat.pos_of_ne_zero (by rintro rfl;norm_num at hK)
  let β := limit/(2*K*cost)
  have hβ : 0 < β := by unfold β;positivity
  have he : β*(2*K*cost) = limit := div_mul_cancel₀ _ (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 4 (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (show 0 < β^4/2 by positivity)))
  obtain ⟨N,hN⟩ := exists_nat_gt ((M+1)/β)
  rw [div_lt_iff₀ hβ] at hN
  refine ⟨β,hβ,N,?_⟩
  intro n hn
  have hn' : (M:ℝ)+1 < β*n := hN.trans_le (by rw [mul_comm];gcongr)
  let l := ⌈β*n⌉₊
  have h1 : β*n ≤ l := Nat.le_ceil _
  have h2 : (l:ℝ) ≤ 2*β*n := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ β*n by positivity),Nat.cast_nonneg (α:=ℝ) M]
  have hm := hM l (Nat.cast_le (α:=ℝ) |>.mp (by linarith))
  rw [div_lt_iff₀ (by positivity)] at hm
  have hh : 2*(n:ℝ)^4 < 2^l := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ β^4 by positivity)
    have hp := pow_le_pow_left₀ (by positivity) h1 4
    rw [mul_pow] at hp
    linarith only [hm,hp]
  refine ⟨K*l,?_,?_⟩
  · rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ K*cost by positivity),
      congrArg (fun x : ℝ => x*n) he]
  intro m h
  apply h1.trans
  apply Nat.cast_le.mpr
  by_contra! hlt
  rw [pow_mul] at h
  have hu : a^K ≤ 1/4 := hK.le
  have hr : (1/2:ℝ)^m < (1/2:ℝ)^l := by
    apply lt_of_le_of_lt h
    rw [show (1/2:ℝ) = 1/4*2 by norm_num,mul_pow]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (pow_le_pow_left₀ (by positivity) hu _)
      hh (by positivity) (by positivity)
  exact not_lt.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le) hr
end Sharp.Link