import Sharp.Induced

/-! Supplementary deterministic argument. The filtering thresholds use only
the common marginal at the two ends of an edge and the local total mass. -/
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}

def Loss (G H : Graph V) (b : ℝ) :=
  ∀ v, (((nb G v \ nb H v).card):ℝ) ≤ b

def StableFractional (G : Graph V) (S : Finset V) (b t : ℝ) :=
  ∀ H : Graph V, H ≤ G → Loss G H t → ∀ J : System H,
    BoundedAt J (b+t) → Nonempty (Transitions (restrictF J S))

lemma heavy {f : V → ℝ} {b c t : ℝ} (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x ≤ b)
    (hc : 0 < c) (ht : b ≤ t*c) :
    ((univ.filter (fun x => c < f x)).card : ℝ) ≤ t := by
  let A := univ.filter (fun x => c < f x)
  apply le_of_mul_le_mul_right _ hc
  calc
    _ = ∑ _x ∈ A, c := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ A, f x := sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf _
    _ ≤ _ := hs.trans ht

namespace PartialQ
variable (Q : PartialQ F) (t : ℝ)

def trim : Graph V where
  Adj v u := G.Adj v u ∧ Q.x v u ≤ 2/t
  symm := ⟨fun v u h => ⟨h.1.symm, by rw [Q.x_symm u v]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma trim_le : Q.trim t ≤ G := fun _ _ h => h.1

lemma trim_loss (ht : 0 < t) : Loss G (Q.trim t) t := by
  intro v
  have hb : ∑ u, Q.x v u ≤ 2 := Q.bound v
  apply le_trans _ (heavy (Q.x_nn v) hb (show 0 < 2/t by positivity) (by
    rw [mul_div_cancel₀ _ ht.ne']))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro u hu
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hu
  refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun h => ?_⟩
  exact h2 (mem_nb.mpr ⟨mem_nb.mp h1,h⟩)

def ban : System (Q.trim t) where
  bad v u w := (Q.trim t).Adj v u ∧ (Q.trim t).Adj v w ∧ u ≠ w ∧
    (F.bad v u w ∨ 2/t^2 < Q.q v u w)
  symm := by
    intro v u w h
    refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
    rw [Q.symm v w u]
    exact h.2.2.2.imp F.symm id
  valid := fun h => ⟨h.1,h.2.1,h.2.2.1⟩

lemma ban_bound {b : ℝ} (ht : 0 < t) (hb : BoundedAt F b) :
    BoundedAt (Q.ban t) (b+t) := by
  intro v u e
  let A := univ.filter (F.bad v u)
  let B := univ.filter (fun w => 2/t^2 < Q.q v u w)
  have h : univ.filter ((Q.ban t).bad v u) ⊆ A ∪ B := by
    intro w hw
    rcases (mem_filter.mp hw).2.2.2.2 with ha|hb'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb'⟩)
  have hB : (B.card:ℝ) ≤ t := heavy (Q.nn v u) e.2 (by positivity) (by
    field_simp; exact le_rfl)
  apply le_trans (Nat.cast_le.mpr ((card_le_card h).trans (card_union_le A B)))
  rw [Nat.cast_add]
  exact add_le_add (hb v u e.1) hB

lemma usable {S : Finset V} (T : Transitions (restrictF (Q.ban t) S))
    {v u w : V} (h : extend S T.q v u w ≠ 0) :
    (G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ ¬ F.bad v u w) ∧
    Q.q v u w ≤ 2/t^2 := by
  obtain ⟨hu,hw,hn,hb⟩ := extend_supp T h
  exact ⟨⟨hu.1,hw.1,hn,fun he => hb ⟨hu,hw,hn,Or.inl he⟩⟩,
    le_of_not_gt fun he => hb ⟨hu,hw,hn,Or.inr he⟩⟩
end PartialQ
end Sharp