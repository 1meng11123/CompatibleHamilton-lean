import Five.Forest
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link
set_option maxHeartbeats 700000
variable {V : Type} {G H : Graph V} {F : System G} {J : System H} {C B : Finset V}
  {u v a b : V} {ρ ω χ α β : ℝ} {L : ℕ}
local notation "n" => (C.card:ℝ)

/-- Connect all ordinary gaps in list order. Put a universal absorber in
the last gap. Its location is chosen before the forest is given. -/
lemma weave (hH : Host H G C) (hc : Connect J C (ω*n) L) (ha : Absorb J C ρ χ α β)
    (R : List (Segment F)) (hi : ∀ p ∈ R, Internal H p)
    (e : H.Adj u v) (g : H.Adj a b) (hu : u ∈ B) (hv : v ∈ B)
    (ha' : a ∈ B) (hb : b ∈ B) (hr : ∀ z ∈ vertices R, z ∈ B)
    (hroom : (B.card:ℝ)+R.length*L ≤ min ω χ*n) :
    ∃ S : Finset V, S ⊆ C ∧ Disjoint S B ∧
      (S.card:ℝ) ≤ R.length*L + α*n ∧
      ∀ M, Ready J C ρ β M → Gaps J u v R a b (S.val+M) := by
  induction R generalizing u v B with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] at hroom
    obtain ⟨S,cap,hs,hdis,hle,he,h⟩ := ha u v b a e g.symm (hH.inside e.symm)
      (hH.inside g) B hu hv hb ha'
      (hroom.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))
    refine ⟨S,hs,hdis,by simpa using hle,?_⟩
    intro M hm
    apply Gaps.last
    rw [← add_assoc]
    exact h M (hm cap he)
  | cons p R ih =>
    have ht : ∀ z ∈ p.verts, z ∈ B := fun z hz => hr z (Multiset.mem_add.mpr (.inl hz))
    have hp := hi p (List.mem_cons_self ..)
    obtain ⟨hx,hi',hj,hy⟩ := p.ends
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at hroom
    have hsize : (B.card:ℝ) ≤ ω*n := by
      linarith only [hroom,mul_le_mul_of_nonneg_right (min_le_left ω χ) (Nat.cast_nonneg (α:=ℝ) C.card),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) R.length) (Nat.cast_nonneg (α:=ℝ) L),Nat.cast_nonneg (α:=ℝ) L]
    obtain ⟨T,hT,htb,hl,hturn⟩ := hc e hp.1.symm (hH.inside e.symm) (hH.inside hp.1)
      B hu hv (ht _ hi') (ht _ hx) hsize
    have hl' : (T.card:ℝ) ≤ L := by exact_mod_cast hl
    obtain ⟨S,hS,hsb,hs,h⟩ := ih (B:=T ∪ B)
      (fun r h => hi r (List.mem_cons_of_mem _ h)) hp.2 (mem_union_right _ (ht _ hj))
      (mem_union_right _ (ht _ hy)) (mem_union_right _ ha') (mem_union_right _ hb)
      (fun z hz => mem_union_right _ (hr z (Multiset.mem_add.mpr (.inr hz))))
      (by linarith only [hroom,cunion T B,hl'])
    rw [disjoint_union_right] at hsb
    refine ⟨T ∪ S,union_subset hT hS,disjoint_union_left.mpr ⟨htb,hsb.2⟩,?_,?_⟩
    · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hs,cunion T S,hl']
    intro M hm
    rw [combine hsb.1.symm,add_assoc]
    exact .more hturn (h M hm)
end Sharp.Paper
