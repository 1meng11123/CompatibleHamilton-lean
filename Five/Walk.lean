import Five.Thin
open Finset Filter
open scoped Classical
noncomputable section
namespace Sharp.Paper

lemma logs {A : ℝ} (ha : 0 < A) (r : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → A * Real.log n ^ r < n := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((Real.isLittleO_pow_log_id_atTop (n:=r)).def
    (show 0 < 1/(2*A) by positivity))
  obtain ⟨N,hN⟩ := exists_nat_gt (max B 1)
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨h,hn'⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  have e := hB _ h.le
  simp only [id_eq, Real.norm_eq_abs,abs_of_pos (show (0:ℝ) < n by linarith)] at e
  have he := (le_abs_self _).trans e
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at he
  linarith

/-- Lemma 4.2, uniform epsilon form of the little-o assertion.
No assumption of full local mass or of a constant (log-free) cap. -/
theorem walk (k : ℕ) (hk : 3 ≤ k) (K : ℝ) (hK : 0 < K) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V)
    (F : System G) (Q : PartialQ F), N ≤ Fintype.card V →
    (1-δ)*Fintype.card V ≤ Q.Z →
    (∀ v u w, Q.q v u w ≤ K * (Real.log (Fintype.card V))^4/(Fintype.card V:ℝ)^2) →
    ∃ P : Finset (Finset V), (∀ T ∈ P, T.card = k ∧ PathOn F T) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧
      (((univ : Finset V) \ P.biUnion id).card:ℝ) ≤ ε*Fintype.card V := by
  have hk' : 2 ≤ k := by omega
  obtain ⟨γ,hγ,L,hL⟩ := PSou_2_2 k hk' ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/γ) ((6*γ+12*(k:ℝ)^2)/γ^4))
  let r := max 1 (max L m)
  let D := r*k
  have hd : r ≤ D := Nat.le_mul_of_pos_right _ (by omega)
  have hd1 : 1 ≤ D := (le_max_left _ _).trans hd
  have hdL : L ≤ D := (le_max_left L m).trans ((le_max_right _ _).trans hd)
  have hdM : m ≤ D := (le_max_right L m).trans ((le_max_right _ _).trans hd)
  obtain ⟨hcodeg,hbound⟩ := max_lt_iff.mp (hm.trans_le (Nat.cast_le.mpr hdM))
  rw [div_lt_iff₀ hγ,mul_comm] at hcodeg
  rw [div_lt_iff₀ (by positivity),mul_comm (D:ℝ)] at hbound
  let δ := 1/(4*((D:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn⟩ := logs (show 0 < Hyper.need k D K by unfold Hyper.need; positivity) 4
  refine ⟨δ,hδ,max n D,?_⟩
  intro V inst G F Q hS hz hq
  let S : Finset V := univ
  let C := K * (Real.log (Fintype.card V))^4
  have hC : 0 ≤ C := by unfold C; positivity
  have hs : S.card = Fintype.card V := card_univ
  have hh : D ≤ S.card := by omega
  have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hbig : Hyper.need k D C < S.card := by
    rw [hs]
    convert hn _ ((le_max_left _ _).trans hS) using 1
    unfold Hyper.need C; ring
  let A : Thin F S C := ⟨Q,fun v _ => Q.bound v,by rw [hs];exact hq,Q.agree⟩
  have hm (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ D) : A.Mass a := by
    have ht : (∑ u ∈ S, ∑ v ∈ S, A.weight u v) = 2*Q.Z := by
      rw [sum_comm]
      unfold PartialQ.Z
      rw [mul_sum]
      exact sum_congr (rfl : S = univ) fun v _ => (show (∑ u, Q.x v u) =
        2*((∑ u, Q.x v u)/2) by ring)
    unfold Thin.Mass
    rw [ht,hs]
    have he : δ*((D:ℝ)+1) = 1/4 := by unfold δ;field_simp
    have hb' : δ*(a+1) ≤ 1/4 := he ▸ (mul_le_mul_of_nonneg_left (by linarith : a+1 ≤ (D:ℝ)+1) hδ.le)
    linarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ a+1 by linarith),
      mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  have eq : S.card*r*k = S.card*D := Nat.mul_assoc _ _ _
  obtain ⟨H,h⟩ := Hyper.thinBuild A hm hk' hC hp hbig (S.card*r) eq.le
  obtain ⟨U,hsub,hmax,hfew⟩ := Hyper.prune_bounds h hγ hd1
    (Hyper.variance h hp eq) hbound.le
  have har : AlmostRegular S U k D γ := by
    refine ⟨fun T ht => ⟨(h.good T (hsub ht)).1,(h.good T (hsub ht)).2.1⟩,hmax,hfew,?_⟩
    intro x _ y _ hxy
    have hd' : codegH U x y ≤ codegH H x y := card_le_card (filter_subset_filter _ hsub)
    exact le_trans (by exact_mod_cast hd'.trans (h.linear _ _ hxy)) hcodeg.le
  obtain ⟨P,hP,hdis,hle⟩ := hL V S U D hdL hh har
  rw [hs] at hle
  exact ⟨P,fun T ht => (h.good T (hsub (hP ht))).2,hdis,hle⟩
end Sharp.Paper
