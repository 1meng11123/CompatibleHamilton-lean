import Sharp.Trim
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G H : Graph V} {J : System H}
  {S : Finset V} {d l η κ ε q τ : ℝ}

lemma restrict_bound {b : ℝ} (hb : BoundedAt J b) (S : Finset V) :
    BoundedAt (restrictF J S) b := by
  intro x u h
  apply le_trans _ (hb x.val u.val h)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Subtype.val
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  exact Subtype.val_injective.injOn

lemma restrict_dense (hd : DenseOn G S d) (hl : Loss G H (η*S.card)) :
    Dense (restrictG H S) (d-η) := by
  intro x
  have h1 : nb G x.val ∩ S ⊆ (nb (restrictG H S) x).image Subtype.val ∪
      (nb G x.val \ nb H x.val) := by
    intro v hv
    obtain ⟨he,hs⟩ := mem_inter.mp hv
    by_cases e : v ∈ nb H x.val
    · exact mem_union_left _ (mem_image.mpr ⟨⟨v,hs⟩,mem_nb.mpr ((mem_nb (G:=H)).mp e),rfl⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,e⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective] at h2
  have h3 := (hd x.val x.property).trans (Nat.cast_le.mpr h2)
  rw [Nat.cast_add] at h3
  rw [Fintype.card_coe]
  linarith [hl x.val]

lemma restrict_indep (hη : 0 < η) (hq : η < q)
    (hn : (0:ℝ) < S.card)
    (hc : ∀ U ⊆ S, (1/2-κ)*S.card ≤ U.card → q*(S.card:ℝ)^2 ≤ ordered G U U)
    (hl : Loss G H (η*S.card)) :
    IndependenceBound (restrictG H S) (1/2-κ) := by
  intro T hi
  rw [Fintype.card_coe]
  by_contra! ht
  let U := T.image Subtype.val
  have he : U.card = T.card := card_image_of_injective _ Subtype.val_injective
  have hu : U ⊆ S := by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact x.property
  have hsum : ordered G U U ≤ ∑ _x ∈ U, η*S.card := by
    apply sum_le_sum
    intro x hx
    apply le_trans _ (hl x)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    obtain ⟨hg,hv'⟩ := mem_inter.mp hv
    refine mem_sdiff.mpr ⟨hg,?_⟩
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv'
    exact fun e => hi i hi' j hj ((mem_nb (G:=H)).mp e)
  rw [sum_const,nsmul_eq_mul] at hsum
  have hx := (hc U hu (by rw [he]; exact ht.le)).trans hsum
  have hp := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hu))
    (mul_pos hη hn).le
  linarith [mul_lt_mul_of_pos_right hq (pow_pos hn 2)]

theorem stable_strict (hd : 1/2 < d) (hu : d < 1) (hl : l < f d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (S : Finset V),
    N ≤ S.card → DenseOn G S d → StableFractional G S (l*S.card) (η*S.card) := by
  obtain ⟨d',l',hd',hle,hl',hf⟩ := strict_slack hd hl
  let η := min (d-d') (l'-l)
  obtain ⟨N,hN⟩ := fractional hd'.le (hle.trans hu) hf
  refine ⟨η,lt_min (sub_pos.mpr hle) (sub_pos.mpr hl'),N,?_⟩
  intro W inst G S hn hG H _ hLoss J hb
  apply hN S (by simpa using hn) (restrictG H S) _ (restrictF J S)
  · intro v u e
    apply (restrict_bound hb S v u e).trans
    rw [Fintype.card_coe,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [show η ≤ l'-l from min_le_right _ _])
      (Nat.cast_nonneg _)
  · intro x
    apply le_trans _ (restrict_dense hG hLoss x)
    exact mul_le_mul_of_nonneg_right (by linarith [show η ≤ d-d' from min_le_left _ _])
      (Nat.cast_nonneg _)

theorem stable_robust (hk : 0 < κ) (hk' : κ < 1/6) (he : 0 < ε) (he' : ε < 1/6)
    (hq : 0 < q) : ∃ τ η : ℝ, 0 < τ ∧ 0 < η ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (G : Graph V) (S : Finset V), N ≤ S.card →
    DenseOn G S (1/2-τ) →
    (∀ U ⊆ S, (1/2-κ)*S.card ≤ U.card → q*(S.card:ℝ)^2 ≤ ordered G U U) →
    StableFractional G S ((1/6-ε)*S.card) (η*S.card) := by
  obtain ⟨τ,ht,N,hN⟩ := fractional_robust hk hk' (ε:=ε/2) (by linarith) (by linarith)
  let η := min (τ/2) (min (ε/2) (q/2))
  have hp : 0 < η := by unfold η; positivity
  have h1 : η ≤ τ/2 := min_le_left _ _
  have h2 : η ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : η ≤ q/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ/2,η,by linarith,hp,N+1,?_⟩
  intro W inst G S hn hG hc H _ hLoss J hb
  have hn' : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  apply hN S (by rw [Fintype.card_coe]; omega) (restrictG H S) _
    (restrict_indep hp (by linarith) hn' hc hLoss) (restrictF J S)
  · intro v u e
    apply (restrict_bound hb S v u e).trans
    rw [Fintype.card_coe,← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hn'.le
  · intro x
    apply le_trans _ (restrict_dense hG hLoss x)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
end Sharp