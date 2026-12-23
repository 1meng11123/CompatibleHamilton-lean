import Sharp.Prune
open Finset
open scoped Classical
noncomputable section
namespace Sharp

variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S : Finset V} {C b η : ℝ}

structure Thin (F : System G) (S : Finset V) (C : ℝ) extends PartialQ F where
  full : ∀ v ∈ S, ∑ u ∈ S, ∑ w ∈ S, q v u w ≤ 2
  cap : ∀ v u w, q v u w ≤ C/(S.card:ℝ)^2
  balance : ∀ v u, ∑ w ∈ S, q v u w = ∑ w ∈ S, q u v w

namespace Thin
variable {R : V → Finset V} {B : ℝ}
variable (Q : Thin F S C)

def weight (u v : V) := ∑ w ∈ S, Q.q v u w

lemma wn (u v : V) : 0 ≤ Q.weight u v := sum_nonneg fun _ _ => Q.nn _ _ _
lemma ws (u v : V) : Q.weight u v = Q.weight v u := Q.balance _ _
lemma column (v : V) (hv : v ∈ S) : ∑ u ∈ S, Q.weight u v ≤ 2 := Q.full v hv
/-- Expected remaining cost, with a penalty that pays for all blocked choices. -/
def loss (c : V → ℝ) (p : ℝ) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | j+1, u, v =>
    ((∑ w ∈ S, Q.q v u w * (c w + loss c p j v w)) + p) / Q.weight u v

variable {c : V → ℝ} {p : ℝ}

lemma loss_nn (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 ≤ p) (j : ℕ) (u v : V) :
    0 ≤ Q.loss c p j u v := by
  induction j generalizing u v with
  | zero => exact le_rfl
  | succ j ih =>
    rw [loss]
    exact div_nonneg (add_nonneg (sum_nonneg fun w hw =>
      mul_nonneg (Q.nn _ _ _) (add_nonneg (hc w hw) (ih v w))) hp) (Q.wn _ _)

lemma loss_total (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 ≤ p) (j : ℕ) :
    ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * Q.loss c p j u v ≤
    j * (2*(∑ v ∈ S, c v)+(S.card:ℝ)^2*p) := by
  induction j with
  | zero => simp [loss]
  | succ j ih =>
    let f (v w : V) := c w + Q.loss c p j v w
    have h (u v : V) : Q.weight u v * Q.loss c p (j+1) u v ≤
        (∑ w ∈ S, Q.q v u w * f v w) + p := by
      rw [loss]
      by_cases e : Q.weight u v = 0
      · rw [e,zero_mul]
        exact add_nonneg (sum_nonneg fun w hw => mul_nonneg (Q.nn _ _ _)
          (add_nonneg (hc w hw) (Q.loss_nn hc hp j v w))) hp
      · rw [mul_div_cancel₀ _ e]
    have eq (v : V) : ∑ u ∈ S, ∑ w ∈ S, Q.q v u w * f v w =
        ∑ w ∈ S, Q.weight v w * f v w := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      rw [← sum_mul,Q.ws v w]
      exact congrArg (· * f v w) (sum_congr rfl fun u _ => Q.symm v u w)
    have ec : ∑ v ∈ S, ∑ w ∈ S, Q.weight v w * c w ≤ 2 * ∑ w ∈ S, c w := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun w hw => by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (Q.column w hw) (hc w hw)
    apply (sum_le_sum (s:=S) fun u _ => sum_le_sum (s:=S) fun v _ => h u v).trans
    rw [sum_comm]
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,eq]
    simp only [f,mul_add,sum_add_distrib,Nat.cast_add,Nat.cast_one]
    linarith [ec]

def Mass (a : ℝ) :=
  (2*a+3/2)*S.card ≤ (∑ u ∈ S, ∑ v ∈ S, Q.weight u v)*(a+1)

theorem start {K : ℕ} (hn : (0:ℝ) < S.card) (hc : ∀ v ∈ S, 0 ≤ c v)
    (hp : 0 ≤ p) (hk : 1 ≤ K) (hsmall : (K:ℝ)*S.card*p ≤ 1)
    {a : ℝ} (hm : Q.Mass a) (ha : ∑ v ∈ S, c v = a*S.card) :
    ∃ u ∈ S, ∃ v ∈ S, 0 < Q.weight u v ∧
      c v + Q.loss c p (K-1) u v < K*(a+1) := by
  by_contra! h
  have h1 : ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * ((K:ℝ)*(a+1)) ≤
      ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * (c v + Q.loss c p (K-1) u v) := by
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    rcases (Q.wn u v).eq_or_lt with e|e
    · simp [← e]
    · exact mul_le_mul_of_nonneg_left (h u hu v hv e) e.le
  have h2 : ∑ u ∈ S, ∑ v ∈ S, Q.weight u v * c v ≤ 2 * ∑ v ∈ S, c v := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun v hv => by rw [← sum_mul];exact mul_le_mul_of_nonneg_right (Q.column v hv) (hc v hv)
  simp only [mul_add (Q.weight _ _) (c _) _,sum_add_distrib,← sum_mul] at h1
  rw [ha] at h2
  have h3 := Q.loss_total hc hp (K-1)
  rw [Nat.cast_sub hk,Nat.cast_one,ha] at h3
  unfold Mass at hm
  have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
  linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) K),
    mul_le_mul_of_nonneg_right hk' hn.le,mul_le_mul_of_nonneg_right hsmall hn.le,
    mul_nonneg (sq_nonneg (S.card:ℝ)) hp,hn]
lemma choose_step (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 < p)
    {j : ℕ} {u v : V} (hx : 0 < Q.weight u v)
    (hl : Q.loss c p (j+1) u v < B)
    (A : Finset V) (ha : A.card*(C/(S.card:ℝ)^2)*B < p) :
    ∃ w ∈ S, w ∉ A ∧ 0 < Q.q v u w ∧
      c w + Q.loss c p j v w ≤ Q.loss c p (j+1) u v := by
  by_contra! h
  let L := Q.loss c p (j+1) u v
  let f (w : V) := c w + Q.loss c p j v w
  have hn : 0 ≤ L := Q.loss_nn hc hp.le _ _ _
  have hb := hn.trans hl.le
  have hq : 0 ≤ C/(S.card:ℝ)^2 := (Q.nn v u v).trans (Q.cap v u v)
  have he : Q.weight u v * L = ∑ w ∈ S, Q.q v u w * f w + p := by
    unfold L f
    rw [loss,mul_div_cancel₀ _ hx.ne']
  have h1 : ∑ w ∈ S, Q.q v u w * L ≤
      ∑ w ∈ S, (Q.q v u w * f w + (if w ∈ A then C/(S.card:ℝ)^2 * B else 0)) := by
    refine sum_le_sum fun w hw => ?_
    split
    · exact le_add_of_nonneg_of_le (mul_nonneg (Q.nn _ _ _)
        (add_nonneg (hc w hw) (Q.loss_nn hc hp.le j v w))) (mul_le_mul (Q.cap _ _ _) hl.le hn hq)
    · next hwa =>
        rw [add_zero]
        rcases (Q.nn v u w).eq_or_lt with e|e
        · simp [← e]
        · exact mul_le_mul_of_nonneg_left (h w hw hwa e).le e.le
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h1
  have hsub : (S.filter (· ∈ A)).card ≤ A.card := card_le_card fun _ hh => (mem_filter.mp hh).2
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hsub) (mul_nonneg hq hb)
  unfold weight at he
  linarith only [he,h1,h2,ha]
end Thin
end Sharp

namespace Sharp.Thin
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S T : Finset V} {C p B a : ℝ} {c : V → ℝ} {R : V → Finset V} {K L : ℕ}
  (Q : Thin F S C)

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
theorem cheap (hmass : Q.Mass a) (hc : ∀ v ∈ S, 0 ≤ c v) (hk : 2 ≤ K)
    (hR : ∀ x y, y ∈ R x → x ∈ R y) (hL : ∀ x ∈ S, (R x).card ≤ L)
    (ha : ∑ v ∈ S, c v = a*S.card) (ha0 : 0 ≤ a)
    (hn : (0:ℝ) < S.card) (hC : 0 ≤ C)
    (hbig : ((K*(L+1):ℕ):ℝ) * C * (K*(a+1)) * K < S.card) :
    ∃ U : Finset V, U ⊆ S ∧ U.card = K ∧ PathOn F U ∧
      (∀ x ∈ U, ∀ y ∈ U, x ≠ y → y ∉ R x) ∧ ∑ x ∈ U, c x < K*(a+1) := by
  have hk0 : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let p := 1 / ((K:ℝ)*S.card)
  have hp : 0 < p := by unfold p; positivity
  have he : (K:ℝ)*S.card*p ≤ 1 := by
    unfold p
    rw [mul_one_div,div_self (by positivity)]
  obtain ⟨u,hu,v,hv,hx,hcost⟩ := Q.start hn hc hp.le (by omega : 1 ≤ K) he hmass ha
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
end Sharp.Thin

namespace Sharp.Hyper
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S T : Finset V} {H : Finset (Finset V)} {k D : ℕ}

theorem thinBuild {C : ℝ} (Q : Thin F S C) (mass : ∀ a : ℝ, 0 ≤ a → a ≤ D → Q.Mass a) (hk : 2 ≤ k) (hC : 0 ≤ C)
    (hn : (0:ℝ) < S.card) (hbig : need k D C < S.card) (j : ℕ) (hj : j*k ≤ S.card*D) :
    ∃ H, Stage F S k D j H := by
  induction j with
  | zero =>
    exact ⟨∅,by constructor <;> simp [codegH,degH,energy]⟩
  | succ j ih =>
    have hle : j*k ≤ S.card*D := by rw [Nat.succ_mul] at hj; omega
    obtain ⟨H,h⟩ := ih hle
    let a := (j:ℝ)*k/S.card
    have ha : a*S.card = (j:ℝ)*k := div_mul_cancel₀ _ hn.ne'
    have ha0 : 0 ≤ a := by unfold a; positivity
    have ha' : a ≤ D := by
      unfold a
      rw [div_le_iff₀ hn,mul_comm (D:ℝ)]
      exact_mod_cast hle
    have hL (x : V) (hx : x ∈ S) : (row H x).card ≤ k*(D+1)*k := by
      apply (card_biUnion_le_card_mul _ id k (fun T hT => (h.good T (mem_filter.mp hT).1).2.1.le)).trans
      exact Nat.mul_le_mul_right k (h.cap x hx)
    have hR (x y : V) (h : y ∈ row H x) : x ∈ row H y := by
      obtain ⟨U,hu,h1,h2⟩ := mem_row.mp h
      exact mem_row.mpr ⟨U,hu,h2,h1⟩
    obtain ⟨T,hs,ht,hp,hr,hc⟩ := Q.cheap (c:=fun x => (degH H x:ℝ))
      (mass a ha0 ha') (fun _ _ => Nat.cast_nonneg _) hk hR hL (h.total.trans ha.symm) ha0 hn hC (by
        unfold need at hbig
        apply lt_of_le_of_lt _ hbig
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact ⟨_,step h hk hs ht hp hr ha ha' hc⟩

end Sharp.Hyper
