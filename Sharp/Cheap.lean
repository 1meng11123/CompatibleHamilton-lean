import Sharp.Grow

open Finset
open scoped Classical
noncomputable section
namespace Sharp.Pool
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S T : Finset V} {C p B a : ℝ} {c : V → ℝ} {R : V → Finset V} {K L : ℕ}
  (Q : Pool F S C)

theorem finish (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 < p)
    (hR : ∀ x y, y ∈ R x → x ∈ R y) (hL : ∀ x ∈ S, (R x).card ≤ L)
    (hsmall : ∀ A : Finset V, A.card ≤ K*(L+1) → A.card*(C/(S.card:ℝ)^2)*B < p)
    (P : Trail F R S T) (j : ℕ) (hj : T.card+j = K)
    (hprev : P.a 1 ∈ S)
    (hx : 0 < Q.weight (P.a 1) (P.a 0))
    (hcost : (∑ x ∈ T, c x) + Q.loss c p j (P.a 1) (P.a 0) < B) :
    ∃ U : Finset V, U ⊆ S ∧ U.card = K ∧ PathOn F U ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ R x) ∧ ∑ x ∈ U, c x < B := by
  induction j generalizing T with
  | zero =>
    refine ⟨T,P.sub,by omega,P.path,P.free,?_⟩
    simpa [loss] using hcost
  | succ j ih =>
    let A := T ∪ T.biUnion R
    have ha : A.card ≤ K*(L+1) := by
      have h := card_biUnion_le_card_mul (s:=T) (f:=R) (n:=L) (fun x hx => hL x (P.sub hx))
      apply (card_union_le T (T.biUnion R)).trans
      nlinarith [Nat.mul_le_mul_right L (show T.card ≤ K by omega)]
    have hT : 0 ≤ ∑ x ∈ T, c x := sum_nonneg fun x h => hc x (P.sub h)
    obtain ⟨w,hw,hA,hq,hl⟩ := Q.choose_step hc hp hx (by linarith : Q.loss c p (j+1) (P.a 1) (P.a 0) < B) A (hsmall _ ha)
    have hne : w ∉ T := fun h => hA (mem_union_left _ h)
    have hnu : w ∉ T.biUnion R := fun h => hA (mem_union_right _ h)
    have hs := Q.supp _ _ _ hq.ne'
    let P' := P.prepend hR w hw hne hnu hs.2.1 hs.2.2.2
    apply ih P' (by rw [card_insert_of_notMem hne]; omega)
    · exact P.sub (P.mem 0 P.pos)
    · change 0 < Q.weight (P.a 0) w
      rw [ws]
      rw [Q.symm] at hq
      exact hq.trans_le (single_le_sum (f:=Q.q (P.a 0) w)
        (fun i _ => Q.nn _ _ _) hprev)
    · change (∑ x ∈ insert w T, c x) + Q.loss c p j (P.a 0) w < B
      rw [sum_insert hne]
      linarith

include Q in
theorem cheap (hc : ∀ v ∈ S, 0 ≤ c v) (hk : 2 ≤ K)
    (hR : ∀ x y, y ∈ R x → x ∈ R y) (hL : ∀ x ∈ S, (R x).card ≤ L)
    (ha : ∑ v ∈ S, c v = a*S.card) (ha0 : 0 ≤ a)
    (hn : (0:ℝ) < S.card) (hC : 0 ≤ C)
    (hbig : ((K*(L+1):ℕ):ℝ) * C * (K*(a+1)) * K < S.card) :
    ∃ U : Finset V, U ⊆ S ∧ U.card = K ∧ PathOn F U ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ R x) ∧ ∑ x ∈ U, c x < K*(a+1) := by
  have hk0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let p := 1 / ((K:ℝ)*S.card)
  have hp : 0 < p := by unfold p; positivity
  have he : (K:ℝ)*S.card*p < 2 := by
    unfold p
    rw [mul_one_div,div_self (by positivity)]
    norm_num
  obtain ⟨u,hu,v,hv,hx,hcost⟩ := Q.start hn hc hp.le (by omega : 1 ≤ K) he ha
  let P : Trail F R S {v} := {
    a := fun i => if i = 0 then v else u
    sub := singleton_subset_iff.mpr hv
    pos := by simp
    mem := by simp
    inj := by simp
    edge := by simp
    ok := by simp
    free := by simp
  }
  apply Q.finish hc hp hR hL _ P (K-1) (by rw [card_singleton];omega) hu hx
  · rw [sum_singleton];exact hcost
  · intro A hA
    have h := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hA)
      (show 0 ≤ C*(K*(a+1))*K by positivity))
    unfold p
    field_simp
    linarith
end Sharp.Pool