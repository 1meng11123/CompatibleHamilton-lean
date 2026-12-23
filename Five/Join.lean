import Sharp.Join
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link
set_option maxHeartbeats 800000
variable {V : Type} {G : Graph V} {F : System G} {C U W : Finset V}
  {u v : V} {m t b ξ : ℝ} {i : ℕ}

def CutsAt (G : Graph V) (C : Finset V) (σ ξ : ℝ) :=
  ∀ U ⊆ C, σ^2/16*C.card ≤ U.card → σ^2/16*C.card ≤ (C \ U).card →
    ξ*(C.card:ℝ)^2 ≤ count G.Adj U (C \ U)

variable [Fintype V] {σ : ℝ} {T : ℕ}
lemma firstLevel (hσ : 0 < σ) (_huσ : σ < 1/2) (hb : BoundedAt F b) (hb0 : 0 ≤ b) (e : G.Adj u v) (hv : v ∈ C)
    (hd : ∀ z ∈ C, 2*b+σ*C.card ≤ deg G.Adj C z)
    (ht : 1 ≤ t) (ht' : t ≤ σ^2*C.card/1000) (ht'' : t ≤ σ*C.card/100) :
    σ^2/16*C.card ≤ (level (reach F C u v m 0) C t).card := by
  let D := reach F C u v m 0
  let A := C.filter (Turn F u v)
  let U := level D C t
  have ha : (σ*C.card/2) ≤ A.card := by
    have he := choices (A:=C) hb e.symm
    change deg G.Adj C v - b - 1 ≤ (A.card:ℝ) at he
    linarith [hd v hv]
  have hl : A.card * ((σ*C.card/2)) ≤ count D A C := by
    apply row
    intro a h
    obtain ⟨hc,hturn⟩ := mem_filter.mp h
    apply le_trans _ (show ((C.filter (Turn F v a)).card:ℝ) ≤ deg D C a from ?_)
    · linarith [hd a hc,choices (A:=C) hb hturn.last.symm]
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,start hturn (mem_filter.mp hx).2 hc⟩
  have hc := hl.trans (mono (s:=D) (filter_subset _ _) (Subset.refl C) (fun _ _ _ _ e => e))
  have hu : U ⊆ C := level_sub
  have hu' : count D C (C \ U) ≤ ((C \ U).card:ℝ)*t + 0*C.card :=
    upper hu (Subset.refl _) (by linarith) (by simp [U])
  rw [splitR hu] at hc
  change σ^2/16*C.card ≤ U.card
  apply le_of_mul_le_mul_left _ (show 0 < (C.card:ℝ) by exact pos_of_mul_pos_right (by linarith : 0 < σ*C.card) hσ.le)
  have hn := Nat.cast_nonneg (α:=ℝ) C.card
  have hx := mul_le_mul (castle (show C \ U ⊆ C from sdiff_subset)) ht' (by linarith) hn
  nlinarith only [hx,hu',hc,total (r:=D) (A:=C) (B:=U),
    mul_le_mul_of_nonneg_right ha (show 0 ≤ σ*C.card by positivity),sq_nonneg (σ*C.card)]

lemma growth (hσ : 0 < σ) (huσ : σ < 1/2) (hb : BoundedAt F b) (hb0 : 0 ≤ b)
    (hd : ∀ z ∈ C, 2*b+σ*C.card ≤ deg G.Adj C z)
    (ht : 1 ≤ t) (_ht' : t ≤ σ^2*C.card/1000) (ht'' : t ≤ σ*C.card/100) (hm : m*C.card ≤ t*t)
    (hm' : m+1 ≤ t) (hξ : 10*t*C.card < σ*ξ*(C.card:ℝ)^2) (cut : CutsAt G C σ ξ)
    (hu : σ^2/16*C.card ≤ (level (reach F C u v m i) C t).card)
    (hi : ((level (reach F C u v m (i+1)) C t \ level (reach F C u v m i) C t).card:ℝ) ≤ t)
    (hj : ((level (reach F C u v m (i+1)) C (b+t) \
      level (reach F C u v m i) C (b+t)).card:ℝ) ≤ t) :
    3*(C.card:ℝ)/4 < (level (reach F C u v m i) C (b+t)).card := by
  let D := reach F C u v m i
  let E := reach F C u v m (i+1)
  let U := level D C t
  let P := level D C (b+t)
  let W := U \ P
  let R := C \ U
  have hp : P ⊆ U := by
    intro x hx
    obtain ⟨h,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h,(show t ≤ b+t by linarith).trans e⟩
  have hu' : U ⊆ C := level_sub
  have hw : W ⊆ C := sdiff_subset.trans hu'
  have hw' : W ⊆ C \ P := sdiff_subset_sdiff hu' (Subset.refl _)
  have hpc := hp.trans hu'
  have ht0 : 0 < t := by linarith
  have hR : count E C R ≤ 2*t*C.card := by
    have he := upper (D:=E) hu' (Subset.refl R) ht0.le hi
    linarith only [he,mul_le_mul_of_nonneg_right (castle (show R ⊆ C from sdiff_subset)) ht0.le]
  have hW : count E C W ≤ W.card*(b+t) + t*C.card :=
    upper hpc hw' (by linarith) hj
  have all (x) (hx : x ∈ P) (y : V) (e : G.Adj x y) : E x y :=
    complete hb (hpc hx) (mem_filter.mp hx).2 hm' e
  have hle : count E W U ≤ count E U W := by
    rw [splitL hp,splitR hp]
    apply add_le_add_left
    rw [swap]
    exact mono (Subset.refl _) (Subset.refl _) fun x hx y _ e => all x hx y e.1.symm
  have hl : W.card*(b+σ*C.card-2*t) ≤ count E W C := by
    apply row
    intro x hx
    have hx' : x ∈ U := (mem_sdiff.mp hx).1
    have h := missing hb (hw hx) (mem_filter.mp hx').2 hm ht0 ht
    change deg G.Adj C x ≤ deg E C x + b + 2*t at h
    linarith only [hd x (hw hx),h]
  have he := hle.trans (mono hu' (Subset.refl _) (fun _ _ _ _ e => e))
  have he' : count E W R ≤ count E C R := mono hw (Subset.refl _) (fun _ _ _ _ e => e)
  rw [splitR hu'] at hl
  change W.card*(b+σ*C.card-2*t) ≤ count E W U + count E W R at hl
  have hn : (0:ℝ) < C.card := pos_of_mul_pos_right (by linarith : 0 < σ*C.card) hσ.le
  have hsmall : σ*W.card ≤ 6*t := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [hl,he.trans hW,he'.trans hR,mul_pos ht0 hn,
      mul_le_mul_of_nonneg_right ht'' (Nat.cast_nonneg (α:=ℝ) W.card)]
  have hc : count G.Adj U R < ξ*(C.card:ℝ)^2 := by
    rw [splitL hp]
    have h1 : count G.Adj P R ≤ count E C R :=
      mono hpc (Subset.refl _) (fun x hx y _ => all x hx y)
    have h2 : count G.Adj W R ≤ (W.card:ℝ)*C.card :=
      total.trans (mul_le_mul_of_nonneg_left (castle sdiff_subset) (Nat.cast_nonneg _))
    apply lt_of_mul_lt_mul_left _ hσ.le
    linarith only [hξ,mul_le_mul_of_nonneg_left (h1.trans hR) hσ.le,
      mul_le_mul_of_nonneg_left h2 hσ.le,mul_le_mul_of_nonneg_right hsmall hn.le,
      mul_le_mul_of_nonneg_right huσ.le (mul_pos ht0 hn).le,mul_pos ht0 hn]
  have hr : ((C \ U).card:ℝ) < σ^2/16*C.card :=
    lt_of_not_ge fun h => not_le.mpr hc (cut U hu' hu h)
  rw [csub hu'] at hr
  have hW' : (W.card:ℝ) ≤ (C.card:ℝ)/8 := by
    apply le_of_mul_le_mul_left _ hσ
    linarith only [hsmall,ht'',mul_pos hσ hn]
  unfold W at hW'
  rw [csub hp] at hW'
  change 3*(C.card:ℝ)/4 < P.card
  linarith only [hr,hW',hn,mul_le_mul_of_nonneg_right (show σ^2 ≤ 1 by nlinarith) hn.le]

lemma wideAt (hσ : 0 < σ) (huσ : σ < 1/2) (hb : BoundedAt F b) (hb0 : 0 ≤ b) (e : G.Adj u v) (hv : v ∈ C)
    (hd : ∀ z ∈ C, 2*b+σ*C.card ≤ deg G.Adj C z)
    (ht : 1 ≤ t) (ht' : t ≤ σ^2*C.card/1000) (ht'' : t ≤ σ*C.card/100) (hm : m*C.card ≤ t*t)
    (hm' : m+1 ≤ t) (hξ : 10*t*C.card < σ*ξ*(C.card:ℝ)^2) (cut : CutsAt G C σ ξ)
    (hT : 2*(C.card:ℝ) < T*t) :
    3*(C.card:ℝ)/4 < (level (reach F C u v m T) C (b+t)).card := by
  let f (s : ℝ) (i : ℕ) : ℝ := (level (reach F C u v m i) C s).card
  have hf (s) : Monotone (f s) := monotone_nat_of_le_succ (fun _ => castle inc)
  have he (s) : f s T ≤ C.card := castle level_sub
  have hz (s) : 0 ≤ f s 0 := Nat.cast_nonneg _
  obtain ⟨i,hi,h1,h2⟩ := quiet (T:=T) (t:=t) (hf t) (hf (b+t))
    (by linarith [he t,he (b+t),hz t,hz (b+t)])
  apply lt_of_lt_of_le _ (hf (b+t) hi.le)
  apply growth hσ huσ hb hb0 hd ht ht' ht'' hm hm' hξ cut
  · exact (firstLevel hσ huσ hb hb0 e hv hd ht ht' ht'').trans (hf t (Nat.zero_le _))
  · rw [csub inc];exact sub_le_iff_le_add'.mpr h1
  · rw [csub inc];exact sub_le_iff_le_add'.mpr h2

theorem connectAt (hσ : 0 < σ) (huσ : σ < 1/2) (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ L N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V)
      (F : System G) (C : Finset V) (b : ℝ), N ≤ C.card → 0 ≤ b → BoundedAt F b →
      (∀ z ∈ C, 2*b+σ*C.card ≤ deg G.Adj C z) →
      CutsAt G C σ ξ → Connect F C (ω*C.card) L := by
  obtain ⟨θ,hθ,hh⟩ := exists_between (show 0 < min (1/100000:ℝ) (min (σ^2/1000) (min (σ/100) (σ*ξ/10))) by positivity)
  obtain ⟨hsmall,hh⟩ := lt_min_iff.mp hh
  obtain ⟨hs1,hh⟩ := lt_min_iff.mp hh
  obtain ⟨hs2,he⟩ := lt_min_iff.mp hh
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
  apply wideAt hσ huσ hb hb0 e hv hd (by linarith [show 0 ≤ θ^2*n by positivity])
    (show θ*n ≤ σ^2*n/1000 by linarith only [mul_le_mul_of_nonneg_right hs1.le hn'.le])
    (show θ*n ≤ σ*n/100 by linarith only [mul_le_mul_of_nonneg_right hs2.le hn'.le]) _ h1 _ hc
  · change 2*n < T*(θ*n)
    linarith only [mul_lt_mul_of_pos_right hT hn']
  · change θ^2*n*n ≤ θ*n*(θ*n)
    exact le_of_eq (by ring)
  · change 10*(θ*n)*n < σ*ξ*n^2
    linarith only [mul_lt_mul_of_pos_right he (sq_pos_of_pos hn')]

/-- Lemma 5.1. The vertices in T are precisely the new ones. The two ends
and two interior endpoints contribute three more edges. -/
theorem join (hσ : 0 < σ) (huσ : σ < 1/2) (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ L N : ℕ, ∀ (W : Type) [Fintype W] (H : Graph W)
      (J : System H) (b : ℝ), N ≤ Fintype.card W → 0 ≤ b → BoundedAt J b →
      (∀ z, 2*b+σ*Fintype.card W ≤ (nb H z).card) →
      CutsAt H univ σ ξ → ∀ u v x y, H.Adj u v → H.Adj x y →
      Disjoint ({u,v} : Finset W) {x,y} → ∀ S : Finset W,
      (S.card:ℝ) ≤ ω*Fintype.card W → Disjoint S {u,v,x,y} →
      ∃ T : Finset W, Disjoint T (S ∪ {u,v,x,y}) ∧ T.card + 3 ≤ L ∧
        Run J u v y x ({v}+{y}+T.val) := by
  obtain ⟨ω,hω,L,N,h⟩ := connectAt hσ huσ hξ
  obtain ⟨M,hM⟩ := exists_nat_gt (8/ω)
  rw [div_lt_iff₀ hω] at hM
  refine ⟨ω/2,by positivity,L+3,max M N,?_⟩
  intro W inst H J b hn hb0 hb hd hc u v x y e g _ S hs _
  have ha : Connect J univ (ω*(univ : Finset W).card) L := h W H J univ b (by rw [card_univ];omega) hb0 hb
    (fun z _ => by rw [card_univ]; exact hd z) hc
  have hB : ((S ∪ {u,v,x,y}).card:ℝ) ≤ ω*(univ : Finset W).card := by
    rw [card_univ]
    have hz : (({u,v,x,y} : Finset W).card:ℝ) ≤ 4 := by
      linarith [cins u {v,x,y},cins v {x,y},cins x {y},
        show (({y} : Finset W).card:ℝ) = 1 by simp]
    linarith [cunion S {u,v,x,y},mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (show M ≤ Fintype.card W by omega)) hω.le]
  obtain ⟨T,_,ht,hl,hr⟩ := ha e g (mem_univ _) (mem_univ _) (S ∪ {u,v,x,y})
    (by simp) (by simp) (by simp) (by simp) hB
  exact ⟨T,ht,by omega,hr⟩
end Sharp.Paper
