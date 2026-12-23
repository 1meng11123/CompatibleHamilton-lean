import Sharp.Hyper
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Hyper
variable {V : Type} {G : Graph V} {F : System G}
  {S T : Finset V} {H : Finset (Finset V)} {k D j : ℕ} {γ : ℝ}

def prune (H : Finset (Finset V)) (X : Finset V) :=
  H.filter (fun T => Disjoint T X)

lemma prune_sub (H : Finset (Finset V)) (X : Finset V) : prune H X ⊆ H := filter_subset _ _

lemma loss_degree (H : Finset (Finset V)) (X : Finset V) (v : V) :
    (degH H v:ℝ) - degH (prune H X) v = degH (H \ prune H X) v := by
  have h : (H \ prune H X).filter (v ∈ ·) =
      H.filter (v ∈ ·) \ (prune H X).filter (v ∈ ·) := by
    ext; simp; tauto
  have hh := filter_subset_filter (fun T => v ∈ T) (prune_sub H X)
  unfold degH
  rw [h,card_sdiff_of_subset hh,Nat.cast_sub (card_le_card hh)]

lemma incidence (S : Finset V) (U : Finset (Finset V)) (k : ℕ)
    (h : ∀ T ∈ U, T.card ≤ k) : ∑ v ∈ S, (degH U v:ℝ) ≤ k*(U.card:ℝ) := by
  have hh (v : V) : (degH U v:ℝ) = ∑ T ∈ U, if v ∈ T then 1 else 0 := by simp [degH]
  simp_rw [hh]
  rw [sum_comm,mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro T ht
  rw [sum_boole]
  exact Nat.cast_le.mpr ((card_le_card (show S.filter (· ∈ T) ⊆ T from
    fun _ hx => (mem_filter.mp hx).2)).trans (h _ ht))

lemma total_loss (h : Stage F S k D j H) {X : Finset V} (hx : X ⊆ S) :
    (∑ v ∈ S, ((degH H v:ℝ) - degH (prune H X) v)) ≤
      (k:ℝ)*(X.card*(k*((D:ℝ)+1))) := by
  have hs : H \ prune H X ⊆ X.biUnion (fun x => H.filter (x ∈ ·)) := by
    intro T ht
    obtain ⟨h1,h2⟩ := mem_sdiff.mp ht
    have hn : ¬ Disjoint T X := fun he => h2 (mem_filter.mpr ⟨h1,he⟩)
    obtain ⟨x,hxt,hxx⟩ := not_disjoint_iff.mp hn
    exact mem_biUnion.mpr ⟨x,hxx,mem_filter.mpr ⟨h1,hxt⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le_card_mul _ _ (k*(D+1))
    (fun x hxx => h.cap x (hx hxx)))
  simp_rw [loss_degree]
  apply (incidence _ _ k (fun T ht => (h.good T (mem_sdiff.mp ht).1).2.1.le)).trans
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (Nat.cast_nonneg _)

lemma prune_bounds (h : Stage F S k D j H) (hγ : 0 < γ) (hd : 1 ≤ D)
    (hv : ∑ x ∈ S, ((degH H x:ℝ)-D)^2 ≤ 3*D*S.card)
    (hb : 6*γ+12*(k:ℝ)^2 ≤ γ^4*D) :
    ∃ U ⊆ H, (∀ v ∈ S, (degH U v:ℝ) ≤ (1+γ)*D) ∧
      ((S.filter (fun v => (degH U v:ℝ) < (1-γ)*D)).card:ℝ) ≤ γ*S.card := by
  let X := S.filter (fun v => (1+γ)*D < (degH H v:ℝ))
  let U := prune H X
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hdp : (0:ℝ) < D := by linarith
  have hx : X ⊆ S := filter_subset _ _
  have hs : (X.card:ℝ) * γ^2 * D ≤ 3*S.card := by
    have hh : ∑ _x ∈ X, (γ*D)^2 ≤ ∑ x ∈ S, ((degH H x:ℝ)-D)^2 := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => sq_nonneg _))
      apply sum_le_sum
      intro v hxx
      apply pow_le_pow_left₀ (by positivity)
      linarith [(mem_filter.mp hxx).2]
    rw [sum_const,nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_right _ hdp
    linarith only [hh,hv]
  have hl := total_loss h hx
  let L (v : V) := (degH H v:ℝ) - degH U v
  have hl' : γ^2 * (∑ v ∈ S, L v) ≤ 6*(k:ℝ)^2*S.card := by
    have hh : γ^2 * (X.card:ℝ) * (D+1:ℝ) ≤ 6*S.card := by
      linarith only [hs,mul_le_mul_of_nonneg_left hd1
        (show 0 ≤ (X.card:ℝ)*γ^2 by positivity)]
    unfold L U
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left hl (sq_nonneg γ)]
  refine ⟨U,prune_sub H X,?_,?_⟩
  · intro v hvs
    by_cases hhi : (1+γ)*D < (degH H v:ℝ)
    · have he : U.filter (v ∈ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T ht
        obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
        exact disjoint_left.mp (mem_filter.mp ht1).2 ht2 (mem_filter.mpr ⟨hvs,hhi⟩)
      rw [degH,he,card_empty,Nat.cast_zero]
      positivity
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (prune_sub H X)))).trans
      (le_of_not_gt hhi)
  · let Y := S.filter (fun v => (degH U v:ℝ) < (1-γ)*D)
    have hh : ∑ _x ∈ Y, (γ*D)^2 ≤
        ∑ v ∈ S, (2*((degH H v:ℝ)-D)^2 + 2*γ*D*L v) := by
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show Y ⊆ S from filter_subset _ _) ?_)
      · apply sum_le_sum
        intro v hy
        have h1 : γ*D ≤ D - (degH U v:ℝ) := by linarith [(mem_filter.mp hy).2]
        unfold L
        linarith only [mul_le_mul_of_nonneg_left h1 (mul_pos hγ hdp).le,
          sq_nonneg ((degH H v:ℝ)-D+γ*D),sq_nonneg ((degH H v:ℝ)-D)]
      · intro v _ _
        have : 0 ≤ L v := by unfold L U;rw [loss_degree];positivity
        positivity
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hh
    change (Y.card:ℝ) ≤ _
    apply le_of_mul_le_mul_right _ (show 0 < γ^3*(D:ℝ)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_left hh hγ.le,
      mul_le_mul_of_nonneg_left hv hγ.le,mul_le_mul_of_nonneg_left hl' hdp.le,
      mul_le_mul_of_nonneg_right hb (show 0 ≤ (S.card:ℝ)*D by positivity)]
end Sharp.Hyper