import Sharp.Rich
open Finset
open scoped Classical
noncomputable section
namespace Sharp
open Link

theorem large_absorption {d l η ξ α : ℝ} (hd0 : 1/2 ≤ d) (hl : 0 ≤ l)
    (hb : 2*l+1/10 ≤ d) (hη : 0 < η) (hξ : 0 < ξ) (hα : 0 < α) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
    ∀ (G : Graph V) (F : System G), Dense G d → BoundedAt F (l*Fintype.card V) →
    Large G η ξ → ∃ S : Finset V, (1-α)*Fintype.card V ≤ S.card ∧
      (Cover F S (β*S.card) → Hamilton F) := by
  obtain ⟨χ,β,hχ,hβ,N,hN⟩ := absorb (lt_min hξ (show 0 < η/1600 by positivity))
    hξ (show 0 < α/2 by positivity)
  obtain ⟨P,hP⟩ := exists_nat_gt (2/min χ (α/2))
  rw [div_lt_iff₀ (lt_min hχ (by positivity))] at hP
  refine ⟨β,hβ,max N P,?_⟩
  intro V inst hn G F hg hf hr
  have hd : Dense G (1/2) := fun z => (mul_le_mul_of_nonneg_right hd0
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))).trans (hg z)
  let n : ℝ := Fintype.card V
  have h2 : 2 < n*min χ (α/2) :=
    hP.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega))
      (le_min hχ.le (by positivity)))
  have hn0 : 0 < n := pos_of_mul_pos_left (by linarith : 0 < n*min χ (α/2))
    (le_min hχ.le (by positivity))
  have h2' := h2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hn0.le)
  have h2'' := h2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hn0.le)
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos (α:=ℝ) |>.mp hn0)
  have hu : (0:ℝ) < (nb G u).card := (mul_pos (by norm_num) hn0).trans_le (hd u)
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp hu)
  have e := mem_nb.mp hv
  have hm (z : V) (_ : z ∈ (univ : Finset V)) :
      2*(l*n)+(univ : Finset V).card/10 ≤ deg G.Adj univ z := by
    rw [card_univ]
    change 2*(l*n)+n/10 ≤ ((nb G z).card:ℝ)
    have he : d*n ≤ (nb G z).card := hg z
    linarith only [he,mul_le_mul_of_nonneg_right hb hn0.le]
  let B : Finset V := {v,u}
  have hB : B.card = 2 := card_pair e.ne.symm
  obtain ⟨A,cap,_,ha,hc,he,ha'⟩ := hN V G F univ (l*n) (by rw [card_univ];omega)
    (mul_nonneg hl hn0.le) hf hm (large_cuts hd hr hη) u v v u e e.symm (mem_univ _)
    (mem_univ _) B (by simp [B]) (by simp [B]) (by simp [B]) (by simp [B])
    (by rw [hB,card_univ];norm_num;unfold n at h2';linarith)
  let S := univ \ (A ∪ B)
  have hS : (S.card:ℝ) = n - (A.card:ℝ) - 2 := by
    unfold S n
    rw [csub (subset_univ _),card_univ,card_union_of_disjoint ha,hB,Nat.cast_add]
    push_cast; ring
  refine ⟨S,?_,?_⟩
  · rw [card_univ] at hc
    change (α/2)*n ≥ (A.card:ℝ) at hc
    change (1-α)*n ≤ (S.card:ℝ)
    linarith
  intro cover
  have hc' : Cover F S (β*(univ : Finset V).card) := by
    obtain ⟨P,h1,h2,h3⟩ := cover
    exact ⟨P,h1,h2,h3.trans (mul_le_mul_of_nonneg_left (castle (subset_univ _)) hβ.le)⟩
  have H := ha' _ (fit_cover (large_rich hd hr hη) he (subset_univ _) hc')
  have heq : ({v}:Multiset V)+{u}+A.val+S.val = univ.val := by
    have h := cpartition (subset_univ (A ∪ B))
    have h' : B.val = {v}+{u} := put (by simpa using e.ne.symm : v ∉ ({u}:Finset V))
    rw [combine ha,h'] at h
    unfold S
    exact Eq.trans (by ac_rfl) h
  rw [heq] at H
  exact H.close

end Sharp