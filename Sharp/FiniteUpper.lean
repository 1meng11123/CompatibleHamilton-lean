import Sharp.NearlyRegular
import Sharp.Factor
import Sharp.Construction

open Finset Sum
open scoped Classical
noncomputable section
namespace Sharp

def Guarantee (n D b : ℕ) :=
  ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ G : Graph V,
    (∀ v, D ≤ (nb G v).card) → ∀ F : System G, BoundedAt F b → Nonempty (Transitions F)

def ExactStar (n D b : ℕ) := Guarantee n D b ∧ ¬ Guarantee n D (b+1)

namespace Blocks
variable {m r k : ℕ}

def joinAdj (r : ℕ) : Fin k ⊕ Fin m → Fin k ⊕ Fin m → Prop
  | inl x,inl y => x ≠ y
  | inr x,inr y => inside r x y
  | _,_ => True

def joined (k : ℕ) (hr : r+2 ≤ m) : Graph (Fin k ⊕ Fin m) where
  Adj := joinAdj r
  symm := by
    constructor
    rintro (x|x) (y|y)
    · exact Ne.symm
    · exact id
    · exact id
    · exact fun h => (inner hr).symm.symm x y h
  loopless := by
    constructor
    rintro (x|x)
    · exact fun h => h rfl
    · exact (inner hr).loopless.irrefl x

theorem join_degree (hr : r+2 ≤ m) (x : Fin k ⊕ Fin m) :
    k+r ≤ (nb (joined k hr) x).card := by
  rw [nb,split_count]
  rcases x with v|v
  · have he : univ.filter (fun u => v ≠ u) = univ.erase v := by ext; simp [ne_comm]
    simp [joined,joinAdj,he]
    omega
  · simp [joined,joinAdj]
    exact (internal_degree hr v).1

def cutMarks (k r : ℕ) (ex : Finset (Fin m)) :
    Fin k ⊕ Fin m → Finset (Fin k ⊕ Fin m)
  | inl _ => ∅
  | inr x => if x ∈ ex then ∅ else (univ.filter (inside r x)).image inr

def valAt : (Fin k ⊕ Fin m) → (Fin k ⊕ Fin m) → ℝ
  | inl _, _ => 1
  | inr _, inl _ => -1
  | inr _, inr _ => 0

def budget (ex : Finset (Fin m)) : Fin k ⊕ Fin m → ℝ
  | inl _ => 2
  | inr x => (if x ∈ ex then 1 else 0) - 1

theorem join_obstruction {ex : Finset (Fin m)} (hr : r+2 ≤ m)
    (hex : 2*k+ex.card < m) :
    ¬ Nonempty (Transitions (marks (joined k hr) (cutMarks k r ex))) := by
  rintro ⟨Q⟩
  have hc (v u w : Fin k ⊕ Fin m) (h : Q.q v u w ≠ 0) :
      valAt v u + valAt v w ≤ budget ex v := by
    obtain ⟨hu,hw,ne,hbad⟩ := Q.support _ _ _ h
    rcases v with x|x
    · norm_num [valAt,budget]
    rcases u with y|y <;> rcases w with z|z <;> simp only [valAt,budget]
    · split <;> norm_num
    · split <;> norm_num
    · split <;> norm_num
    · split
      · norm_num
      · next hne =>
          apply False.elim
          apply hbad
          refine ⟨hu,hw,ne,?_,?_⟩
          · simp [cutMarks,hne]
            exact hu
          · simp [cutMarks,hne]
            exact hw
  have hh := Q.global_cost valAt (budget ex) hc (by
    rintro (x|x) (y|y) _ <;> norm_num [valAt])
  simp [Fintype.sum_sum_type,budget,sum_sub_distrib] at hh
  have ht : (2:ℝ)*k + ex.card < m := by exact_mod_cast hex
  linarith

theorem example_finite {b : ℕ} {ex : Finset (Fin m)} (hr : r+2 ≤ m)
    (hex : 2*k+ex.card < m)
    (hb : ∀ x : Fin m, x ∉ ex →
      r+(if m%2=1 ∧ r%2=1 ∧ x.val=m/2 then 1 else 0) ≤ b+1) :
    ¬ Guarantee (k+m) (k+r) b := by
  intro h
  apply join_obstruction hr hex
  apply h _ (by simp) (joined k hr) (join_degree hr)
  apply marks_bound
  rintro (v|x)
  · simp [cutMarks]
  by_cases hx : x ∈ ex
  · simp [cutMarks,hx]
  simp only [cutMarks,if_neg hx]
  exact card_image_le.trans ((internal_degree hr x).2.trans (hb x hx))

theorem finite_upper {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 3) (hr : 1 ≤ r)
    (hs : r+2 ≤ 2*k+ℓ) :
    ¬ Guarantee (3*k+ℓ) (k+r) (if ℓ=1 ∧ r%2=1 then r else r-1) := by
  rw [show 3*k+ℓ = k+(2*k+ℓ) by omega]
  by_cases hx : ℓ=3 ∧ r%2=1
  · let x : Fin (2*k+ℓ) := ⟨(2*k+ℓ)/2,by omega⟩
    apply example_finite (ex:={x}) hs (by rw [card_singleton];omega)
    intro y hy
    have hne : y.val ≠ (2*k+ℓ)/2 := fun e => hy (mem_singleton.mpr (Fin.ext e))
    split_ifs <;> omega
  · apply example_finite (ex:=∅) hs (by rw [card_empty]; omega)
    intro y _
    split_ifs <;> omega
end Blocks
end Sharp