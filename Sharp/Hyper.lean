import Sharp.Cheap
import Sharp.Nibble

open Finset
open scoped Classical
noncomputable section
namespace Sharp.Hyper
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S T : Finset V} {H : Finset (Finset V)} {k D : ℕ}

def row (H : Finset (Finset V)) (x : V) := (H.filter (x ∈ ·)).biUnion id

omit [Fintype V] in
lemma mem_row {x y : V} : y ∈ row H x ↔ ∃ T ∈ H, x ∈ T ∧ y ∈ T := by
  simp [row,and_assoc]

def energy (H : Finset (Finset V)) (S : Finset V) : ℝ := ∑ x ∈ S, (degH H x:ℝ)^2

structure Stage (F : System G) (S : Finset V) (k D j : ℕ) (H : Finset (Finset V)) : Prop where
  good : ∀ T ∈ H, T ⊆ S ∧ T.card = k ∧ PathOn F T
  linear : ∀ x y, x ≠ y → codegH H x y ≤ 1
  cap : ∀ x ∈ S, degH H x ≤ k*(D+1)
  total : ∑ x ∈ S, (degH H x:ℝ) = j*k
  bound : energy H S * S.card ≤ ((j:ℝ)*k)^2 + 3*(j:ℝ)*k*S.card

omit [Fintype V] in
lemma deg_insert (h : T ∉ H) (x : V) :
    degH (insert T H) x = degH H x + if x ∈ T then 1 else 0 := by
  unfold degH
  rw [filter_insert]
  split <;> simp [h]

omit [Fintype V] in
lemma not_old (hk : 2 ≤ k) (ht : T.card = k)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ row H x) : T ∉ H := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  exact fun hh => h x hx y hy ne (mem_row.mpr ⟨T,hh,hx,hy⟩)

omit [Fintype V] in
lemma energy_insert (h : T ∉ H) (hs : T ⊆ S) :
    energy (insert T H) S = energy H S + 2*(∑ x ∈ T, (degH H x:ℝ)) + T.card := by
  have e (x : V) : (degH (insert T H) x:ℝ)^2 =
      (degH H x:ℝ)^2 + (if x ∈ T then 2*(degH H x:ℝ) else 0) +
      (if x ∈ T then 1 else 0) := by
    rw [deg_insert h]; split <;> push_cast <;> ring
  unfold energy
  simp only [e,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,nsmul_eq_mul,mul_one,mul_sum]

omit [Fintype V] in
lemma step {j : ℕ} (hj : Stage F S k D j H) (hk : 2 ≤ k)
    (hs : T ⊆ S) (ht : T.card = k) (hp : PathOn F T)
    (hr : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ row H x)
    {a : ℝ} (ha : a*S.card = (j:ℝ)*k) (ha' : a ≤ D)
    (hc : ∑ x ∈ T, (degH H x:ℝ) < k*(a+1)) : Stage F S k D (j+1) (insert T H) := by
  have hn := not_old hk ht hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro U hu
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨hs,ht,hp⟩
    exact hj.good U h
  · intro x y hne
    by_cases h : x ∈ T ∧ y ∈ T
    · have hz : H.filter (fun U => x ∈ U ∧ y ∈ U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro U hu
        exact hr x h.1 y h.2 hne (mem_row.mpr ⟨U,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)
      rw [codegH,filter_insert,if_pos h,hz]; simp
    · rw [codegH,filter_insert,if_neg h]; exact hj.linear x y hne
  · intro x hx
    rw [deg_insert hn]
    split
    · next h =>
        have hh := single_le_sum (f:=fun u => (degH H u:ℝ)) (s:=T) (fun _ _ => Nat.cast_nonneg _) h
        have he : (degH H x:ℝ) < k*((D:ℝ)+1) := hh.trans_lt (hc.trans_le
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
        exact_mod_cast (show degH H x < k*(D+1) by exact_mod_cast he)
    · simpa using hj.cap x hx
  · simp only [deg_insert hn,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs,ht,hj.total]
    ring
  · rw [energy_insert hn hs,ht,Nat.cast_succ]
    have he := mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α:=ℝ) S.card)
    linarith only [he,hj.bound,congrArg (fun x => (k:ℝ)*x) ha,sq_nonneg (k:ℝ)]


def need (k D : ℕ) (C : ℝ) : ℝ :=
  ((k*(k*(D+1)*k+1):ℕ):ℝ) * C * (k*((D:ℝ)+1)) * k

theorem build {C : ℝ} (Q : Pool F S C) (hk : 2 ≤ k) (hC : 0 ≤ C)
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
      (fun _ _ => Nat.cast_nonneg _) hk hR hL (h.total.trans ha.symm) ha0 hn hC (by
        unfold need at hbig
        apply lt_of_le_of_lt _ hbig
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    exact ⟨_,step h hk hs ht hp hr ha ha' hc⟩

omit [Fintype V] in
theorem variance {j : ℕ} (h : Stage F S k D j H) (hn : (0:ℝ) < S.card)
    (hj : j*k = S.card*D) :
    ∑ x ∈ S, ((degH H x:ℝ)-D)^2 ≤ 3*D*S.card := by
  have he : (j:ℝ)*k = S.card*(D:ℝ) := by exact_mod_cast hj
  have hb := h.bound
  rw [he] at hb
  have ht := h.total.trans he
  have h1 : energy H S ≤ S.card*(D:ℝ)^2 + 3*D*S.card := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [hb,congrArg (fun t => 3*t*(S.card:ℝ)) he]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
  have hm : ∑ x ∈ S, 2*(degH H x:ℝ)*D = 2*(S.card*(D:ℝ))*D := by
    rw [← sum_mul,← mul_sum,ht]
  unfold energy at h1
  linarith
end Sharp.Hyper