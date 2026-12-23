import Sharp.Prune
import Sharp.Stability
open Finset
open scoped Classical
noncomputable section
namespace Sharp

theorem pool_cover {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G)
    (S : Finset V), N ≤ S.card → Pool F S C → Cover F S (β*S.card) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 2 (2/β))
  obtain ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hk' : 2 ≤ k := by exact_mod_cast hk1.le
  obtain ⟨γ,hγ,L,hL⟩ := nibble_cover hβ hk2 hk'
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
  obtain ⟨n,hn⟩ := exists_nat_gt (Hyper.need k D C)
  refine ⟨max n D,?_⟩
  intro V inst G F S hS Q
  have hh : D ≤ S.card := (le_max_right _ _).trans hS
  have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hbig := hn.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hS))
  have eq : S.card*r*k = S.card*D := Nat.mul_assoc _ _ _
  obtain ⟨H,h⟩ := Hyper.build Q hk' hC hp hbig (S.card*r) eq.le
  obtain ⟨U,hs,hmax,hfew⟩ := Hyper.prune_bounds h hγ hd1
    (Hyper.variance h hp eq) hbound.le
  apply hL V G F S U D hdL hh
  · refine ⟨fun T ht => ⟨(h.good T (hs ht)).1,(h.good T (hs ht)).2.1⟩,hmax,hfew,?_⟩
    intro x _ y _ hxy
    have he : codegH U x y ≤ codegH H x y := card_le_card (filter_subset_filter _ hs)
    exact le_trans (by exact_mod_cast he.trans (h.linear _ _ hxy)) hcodeg.le
  · exact fun T ht => (h.good T (hs ht)).2.2

/-- Prop. cover(i), via bounded transitions and a deterministic path selection. -/
theorem strict_covers : StrictCovers := by
  intro d l hd hu _ hl β hβ
  obtain ⟨η,he,N,hN⟩ := stable_strict hd hu hl
  obtain ⟨M,hM⟩ := pool_cover (C:=4/η^2) (by positivity) hβ
  refine ⟨max (max N M) 1,?_⟩
  intro W inst G F S hn hG hF
  have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  obtain ⟨Q⟩ := pool_of_stability (mul_pos he hp) hF (hN W G S (by omega) hG)
  exact hM W G F S (by omega) Q

/-- Prop. cover(ii), with τ chosen independently of β. -/
theorem robust_covers : RobustCovers := by
  intro κ ε q hk hk' he he' hq
  obtain ⟨τ,η,ht,hη,N,hN⟩ := stable_robust hk hk' he he' hq
  refine ⟨τ,ht,?_⟩
  intro β hβ
  obtain ⟨M,hM⟩ := pool_cover (C:=4/η^2) (by positivity) hβ
  refine ⟨max (max N M) 1,?_⟩
  intro W inst G F S hn hG hF hU
  have hp : (0:ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  obtain ⟨Q⟩ := pool_of_stability (mul_pos hη hp) hF (hN W G S (by omega) hG hU)
  exact hM W G F S (by omega) Q

end Sharp