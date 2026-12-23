import Sharp.Bipartite

open Finset
open scoped Classical
noncomputable section
namespace Sharp.Cross
variable {V : Type} [Fintype V] {G H : Graph V} {M : V → Finset V}
    {m : ℕ} {L R : Finset V}

lemma univ_copy {F : System G} (Q : Transitions F) :
    Nonempty (Transitions (restrictF F univ)) := by
  let q (x y z : (univ : Finset V)) := Q.q x y z
  have hs (x y : (univ : Finset V)) : ∑ z, q x y z = ∑ z, Q.q x y z := by
    exact (subtype_sum univ (Q.q x y) (by simp)).symm
  refine ⟨⟨q,fun _ _ _ => Q.nonneg _ _ _,fun _ _ _ => Q.symm _ _ _,?_,?_,?_⟩⟩
  · intro v u w he
    obtain ⟨h1,h2,h3,h4⟩ := Q.support v u w he
    exact ⟨h1,h2,fun h => h3 (congrArg Subtype.val h),h4⟩
  · intro v
    simp only [hs]
    rw [← subtype_sum univ (fun u => ∑ w, Q.q v u w) (by simp)]
    exact Q.total v
  · intro v u
    rw [hs,hs]
    exact Q.agree _ _

lemma across_loss (hr : R.card = m)
    (hd : ∀ v ∈ L, (19:ℝ)/20*m ≤ ((nb G v ∩ R).card:ℝ))
    (hl : Loss G H ((1:ℝ)/200*m)) : Across H L R m := by
  intro x hx
  have hs : R \ nb H x ⊆ (R \ nb G x) ∪ (nb G x \ nb H x) := by
    intro v h
    simp only [mem_sdiff,mem_union] at *
    tauto
  have hc := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hc
  have he : ((R \ nb G x).card:ℝ) + (nb G x ∩ R).card = m := by
    rw [← hr,inter_comm]
    exact_mod_cast card_sdiff_add_card_inter R (nb G x)
  linarith [hd x hx,hl x,Nat.cast_nonneg (α:=ℝ) m]

theorem balanced_stable (h : Disjoint L R) (hc : L ∪ R = univ)
    (hpos : 200 ≤ m) (hl : L.card = m) (hr : R.card = m)
    (ha : ∀ v ∈ L, (19:ℝ)/20*m ≤ ((nb G v ∩ R).card:ℝ))
    (ha' : ∀ v ∈ R, (19:ℝ)/20*m ≤ ((nb G v ∩ L).card:ℝ)) :
    StableFractional G univ (2/5*m) ((1/400)*(univ : Finset V).card) := by
  have he : ((univ : Finset V).card:ℝ) = 2*m := by
    rw [← hc,card_union_of_disjoint h,hl,hr,Nat.cast_add];ring
  rw [he,show (1:ℝ)/400*(2*m) = 1/200*m by ring]
  intro H _ hloss J hb
  have hb' : BoundedAt J (405/1000*m) := by
    rw [show (405:ℝ)/1000*m = 2/5*m + 1/200*m by ring]
    exact hb
  obtain ⟨Q⟩ := balanced_fractional h hc hpos hl hr (across_loss hr ha hloss)
    (across_loss hl ha' hloss) hb'
  exact univ_copy Q

/-- Prop:cover(iii). It suffices to impose the degree lower bound across the cut. -/
theorem balanced_covers {β : ℝ} (hβ : 0 < β) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G)
    (L R : Finset V) (m : ℕ), N ≤ m → Disjoint L R → L ∪ R = univ →
    L.card = m → R.card = m →
    (∀ v ∈ L, (19:ℝ)/20*m ≤ ((nb G v ∩ R).card:ℝ)) →
    (∀ v ∈ R, (19:ℝ)/20*m ≤ ((nb G v ∩ L).card:ℝ)) →
    BoundedAt F (2/5*m) → Cover F univ (β*(2*m)) := by
  obtain ⟨N,hN⟩ := pool_cover (C:=4/(1/400)^2) (by norm_num) hβ
  refine ⟨max N 200,?_⟩
  intro W inst G F L R m hn h hc hl hr ha ha' hb
  have he : (univ : Finset W).card = m+m := by rw [← hc,card_union_of_disjoint h,hl,hr]
  have hp : (0:ℝ) < (univ : Finset W).card := by exact_mod_cast (show 0 < (univ : Finset W).card by omega)
  have hs := balanced_stable h hc (by omega) hl hr ha ha'
  obtain ⟨Q⟩ := pool_of_stability (mul_pos (by norm_num : (0:ℝ) < 1/400) hp) hb hs
  have hr' := hN W G F univ (by omega) Q
  rw [he,Nat.cast_add,← two_mul] at hr'
  exact hr'
end Sharp.Cross