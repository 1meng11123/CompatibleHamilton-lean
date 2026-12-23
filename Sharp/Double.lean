import Sharp.Hall
import Sharp.Counts
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V} {k : V → Tag}
variable {d l : ℝ}

def mass (k : V → Tag) (p : Tag → ℤ) : ℝ := ∑ x, (p (k x) : ℝ)

omit [Fintype V] in
lemma bit_cases (M : V → Finset V) (v u : V) : bit M v u = 0 ∨ bit M v u = 1 := by
  unfold bit; split <;> simp

lemma double_count (hd : Dense G d) (hm : ∀ v, ((M v).card : ℝ) ≤ l*Fintype.card V)
    (p c : Tag → ℤ) (hp : ∀ z, 0 ≤ p z) (hc : ∀ z, 0 ≤ c z)
    (he : ∀ x y, G.Adj x y →
      p (k x)*(1-(k y).E)+p (k y)*(1-(k x).E) ≤
      c (k x)*bit M x y+c (k y)*bit M y x) :
    mass k p * (d*Fintype.card V - mass k Tag.E) ≤ mass k c * (l*Fintype.card V) := by
  let D (x y : V) : ℝ := if G.Adj x y then 1 else 0
  let f (x y : V) : ℝ := p (k x) * (D x y - (k y).E)
  let g (x y : V) : ℝ := c (k x) * (bit M x y : ℝ)
  have low : mass k p * (d*Fintype.card V - mass k Tag.E) ≤ ∑ x, ∑ y, f x y := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    simp only [f,← mul_sum,sum_sub_distrib]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hp (k x))
    have hh : d * Fintype.card V ≤ ∑ y, D x y := by simpa [D,nb] using hd x
    exact sub_le_sub hh le_rfl
  have high : ∑ x, ∑ y, g x y ≤ mass k c * (l*Fintype.card V) := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    simp only [g,← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast hc (k x))
    simpa [bit] using hm x
  have mid : ∑ x, ∑ y, (f x y + f y x) ≤ ∑ x, ∑ y, (g x y + g y x) := by
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    by_cases h : G.Adj x y
    · simp only [f,g,D,if_pos h,if_pos h.symm]
      exact_mod_cast he x y h
    · have aux (x y : V) (h : ¬ G.Adj x y) : f x y ≤ g x y := by
        have h0 : (0:ℝ) ≤ (k y).E := by exact_mod_cast (k y).local_bounds.2.2.2.2.1
        have h1 : (0:ℝ) ≤ bit M x y := by rcases bit_cases M x y with h|h <;> simp [h]
        simp only [f,g,D,if_neg h]
        exact (mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp (k x))
          (sub_nonpos.mpr h0)).trans (mul_nonneg (by exact_mod_cast hc (k x)) h1)
      exact add_le_add (aux x y h) (aux y x (fun e => h e.symm))
  simp only [sum_add_distrib] at mid
  rw [sum_comm (f:=fun x y => f y x),sum_comm (f:=fun x y => g y x)] at mid
  linarith only [low,high,mid]

omit [Fintype V] in
lemma adjacent_hi (hk : Legal G M k) {x y : V} (e : G.Adj x y) :
    0 ≤ (k x).hi + (k y).hi := by
  have h (z : Tag) (i : ℤ) : z.price i ≤ z.hi := by
    unfold Tag.price; split; exact le_rfl; exact z.h3
  exact (hk x y e).trans (add_le_add (h _ _) (h _ _))

lemma sparse_rows (hk : Legal G M k) (hd : Dense G d)
    (ha : 0 < mass k Tag.A) : mass k Tag.R ≤ Fintype.card V - d*Fintype.card V := by
  have han : ∃ x, (k x).A = 1 := by
    by_contra! hn
    apply not_lt.mpr _ ha
    unfold mass
    apply sum_nonpos
    intro i _
    have hi := hn i
    unfold Tag.A at hi ⊢
    split at hi <;> simp_all
  obtain ⟨x,hax⟩ := han
  have h : ∑ y, (((k y).R:ℝ) + (if G.Adj x y then 1 else 0)) ≤ ∑ _y : V, (1:ℝ) := by
    apply sum_le_sum
    intro y _
    split
    · next e => simp [Tag.forbid _ _ (adjacent_hi hk e) hax]
    · unfold Tag.R; split <;> norm_num
  simp only [sum_add_distrib,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  change mass k Tag.R + ((nb G x).card:ℝ) ≤ Fintype.card V at h
  linarith [hd x]
end Sharp