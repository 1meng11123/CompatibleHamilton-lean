import Sharp.Bridge
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {C : Finset V}
  {ξ η : ℝ}

/-- Lemma join in the common regime σ=1/10. L counts the new vertices.
The ambient type may contain vertices outside the core C. -/
theorem join (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ L N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V)
      (F : System G) (C : Finset V) (b : ℝ), N ≤ C.card → 0 ≤ b → BoundedAt F b →
      (∀ z ∈ C, 2*b+(C.card:ℝ)/10 ≤ deg G.Adj C z) →
      Cuts G C ξ → Connect F C (ω*C.card) L := by
  obtain ⟨θ,hθ,hh⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/100000)
    (show 0 < ξ/100 by positivity))
  obtain ⟨hsmall,he⟩ := lt_min_iff.mp hh
  obtain ⟨T,hT⟩ := exists_nat_gt (2/θ)
  rw [div_lt_iff₀ hθ] at hT
  let ω := θ^2/2
  have hω : 0 < ω := by unfold ω; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*T+4)/ω)
  rw [div_lt_iff₀ hω] at hN
  refine ⟨ω,hω,2*T+3,N,?_⟩
  intro W inst H F S b hn hb0 hb hd hc
  let n : ℝ := S.card
  have hlarge : 2*(T:ℝ)+4 < ω*n :=
    hN.trans_le (by rw [mul_comm];exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hω.le)
  have hn' : 0 < n := pos_of_mul_pos_right (by linarith [Nat.cast_nonneg (α:=ℝ) T] :
    0 < ω*n) hω.le
  have h1 : θ^2*n+1 ≤ θ*n := by
    have hh : 2*θ^2 ≤ θ := by nlinarith
    unfold ω at hlarge
    linarith [mul_le_mul_of_nonneg_right hh hn'.le,Nat.cast_nonneg (α:=ℝ) T]
  have h2 : θ*n ≤ n/100000 := by linarith [mul_le_mul_of_nonneg_right hsmall.le hn'.le]
  unfold Connect
  intro a v' x y
  refine bridge (u:=a) (v:=v') (x:=x) (y:=y) (m:=θ^2*n) (t:=θ*n) (T:=T) (ω:=ω*n) hb hb0 ?_ h1 h2 (by unfold ω at *;linarith)
  intro u v e hv
  apply wide hb hb0 e hv hd (by linarith [show 0 ≤ θ^2*n by positivity]) h2 _ h1 _ hc
  · change 2*n < T*(θ*n)
    linarith only [mul_lt_mul_of_pos_right hT hn']
  · change θ^2*n*n ≤ θ*n*(θ*n)
    exact le_of_eq (by ring)
  · change 100*(θ*n)*n < ξ*n^2
    linarith only [mul_lt_mul_of_pos_right he (sq_pos_of_pos hn')]

omit [Fintype V] in
lemma count_symm {X Y : Finset V} : count G.Adj X Y = count G.Adj Y X := by
  rw [swap]
  have eq : flip G.Adj = G.Adj := by
    funext x y
    exact propext ⟨fun e => SimpleGraph.Adj.symm e,fun e => SimpleGraph.Adj.symm e⟩
  rw [eq]

theorem large_cuts (hd : Dense G (1/2)) (hl : Large G η ξ) (he : 0 < η) :
    Cuts G univ (min ξ (η/1600)) := by
  intro U _ hu hv
  let W := (univ : Finset V) \ U
  let n : ℝ := Fintype.card V
  have small (A B : Finset V) (ha : n/1600 ≤ A.card)
      (hb : (1/2+η)*n ≤ B.card) :
      min ξ (η/1600)*n^2 ≤ count G.Adj A B := by
    rw [graph_count]
    apply le_trans _ (ordered_lower hd A B)
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hd' : η*n ≤ 1/2*n+B.card-n := by linarith
    change _ ≤ A.card*(1/2*n+B.card-n)
    linarith only [mul_le_mul ha hd' (mul_nonneg he.le hn) (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_right (min_le_right ξ (η/1600)) (sq_nonneg n)]
  have hw : (W.card:ℝ) = n-(U.card:ℝ) := by simp [W,csub (subset_univ U),n]
  rw [card_univ] at hu hv ⊢
  change n/1600 ≤ U.card at hu
  change n/1600 ≤ W.card at hv
  change _ ≤ count G.Adj U W
  by_cases h : (1/2-η)*n ≤ U.card
  · by_cases h' : (1/2-η)*n ≤ W.card
    · rw [graph_count]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg n))
        (hl U W h h')
    rw [count_symm]
    exact small W U hv (by linarith)
  exact small U W hu (by linarith)
end Sharp.Link