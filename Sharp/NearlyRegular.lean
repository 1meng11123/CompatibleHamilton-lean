import Sharp.Arcs
import Sharp.Model
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Blocks
variable {m r h : ℕ}

/-- All edges at ordinary (linear) distance floor(m/2).
For odd m only the middle vertex has two such neighbours. -/
def extra (x y : Fin m) := x.val + m/2 = y.val ∨ y.val + m/2 = x.val

lemma extra_card (hm : 2 ≤ m) (x : Fin m) :
    1 ≤ (univ.filter (extra x)).card ∧
    (univ.filter (extra x)).card ≤ 1 + (if m%2 = 1 ∧ x.val = m/2 then 1 else 0) := by
  constructor
  · apply card_pos.mpr
    by_cases h : x.val < m/2
    · exact ⟨⟨x.val+m/2,by omega⟩,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
    · exact ⟨⟨x.val-m/2,by omega⟩,mem_filter.mpr ⟨mem_univ _,Or.inr (by dsimp; omega)⟩⟩
  · split
    · have hs : (univ.filter (extra x)).image Fin.val ⊆ {x.val+m/2,x.val-m/2} := by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        have he := (mem_filter.mp hy).2
        simp only [mem_insert,mem_singleton]
        unfold extra at he
        omega
      have hc := (card_le_card hs).trans (card_insert_le _ _)
      rwa [card_image_of_injective _ Fin.val_injective,card_singleton] at hc
    · apply card_le_one.mpr
      intro y hy z hz
      simp only [mem_filter,extra] at hy hz
      omega

def inside (r : ℕ) (x y : Fin m) :=
  (arc (r/2) x y ∨ arc (r/2) y x) ∨ (r%2=1 ∧ extra x y)

lemma no_extra_arc (hh : h < m/2) {x y : Fin m} (he : extra x y) : ¬ arc h x y := by
  rintro ⟨i,hi⟩
  have lt : i.val+1 < m/2 := by omega
  have aux (s j : ℕ) (hs : s < m) (hj : j < m) :
      (s+j)%m = s+j ∨ m ≤ s+j ∧ (s+j)%m = s+j-m := by
    by_cases h : s+j < m
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · right
      refine ⟨by omega,?_⟩
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have := aux x.val (i.val+1) x.isLt (by omega)
  have hy := y.isLt
  unfold extra at he
  omega

lemma internal_degree (hr : r+2 ≤ m) (x : Fin m) :
    r ≤ (univ.filter (inside r x)).card ∧
    (univ.filter (inside r x)).card ≤ r+
      (if m%2 = 1 ∧ r%2 = 1 ∧ x.val = m/2 then 1 else 0) := by
  have hd := arc_count (h:=r/2) (by omega) x
  by_cases h : r%2 = 1
  · have hh : r/2 < m/2 := by omega
    have hdis : Disjoint (univ.filter fun y => arc (r/2) x y ∨ arc (r/2) y x)
        (univ.filter (extra x)) := by
      apply disjoint_left.mpr
      intro y hy he
      have e := (mem_filter.mp he).2
      rcases (mem_filter.mp hy).2 with a|a
      · exact no_extra_arc hh e a
      · exact no_extra_arc hh (Or.symm e) a
    have he := extra_card (by omega) x
    simp only [inside,h,true_and]
    rw [filter_or,card_union_of_disjoint hdis,hd]
    split_ifs at * <;> omega
  · simp only [inside,h,false_and,or_false,hd,if_false,and_false]
    omega

def inner (hr : r+2 ≤ m) : Graph (Fin m) where
  Adj := inside r
  symm := by
    constructor
    intro v w
    unfold inside extra
    simp only [or_comm]
    exact id
  loopless := by
    constructor
    intro v
    have ha : ¬ arc (r/2) v v := fun h => arc_asymm (by omega) h h
    simp [inside,ha,extra]
    omega
end Sharp.Blocks