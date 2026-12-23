import Sharp.Reach
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C U W : Finset V}
  {u v : V} {m t b ξ : ℝ} {i : ℕ}

def Cuts (G : Graph V) (C : Finset V) (ξ : ℝ) :=
  ∀ U ⊆ C, (C.card:ℝ)/1600 ≤ U.card → (C.card:ℝ)/1600 ≤ (C \ U).card →
    ξ*(C.card:ℝ)^2 ≤ count G.Adj U (C \ U)

lemma upper {D : V → V → Prop} (_h : U ⊆ C) (hw : W ⊆ C \ U)
    (ht : 0 ≤ t) (hi : ((level D C t \ U).card:ℝ) ≤ m) :
    count D C W ≤ W.card*t + m*C.card := by
  let Z := W ∩ level D C t
  have hz : (Z.card:ℝ) ≤ m := by
    apply le_trans _ hi
    apply castle
    intro x hx
    obtain ⟨hx,he⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨he,(mem_sdiff.mp (hw hx)).2⟩
  have hz' : Z ⊆ W := inter_subset_left
  have hl : count (flip D) (W \ Z) C ≤ ((W \ Z).card:ℝ)*t := by
    apply cap
    intro x hx
    obtain ⟨hx,hz⟩ := mem_sdiff.mp hx
    apply le_of_not_ge
    intro he
    exact hz (mem_inter.mpr ⟨hx,mem_filter.mpr ⟨(mem_sdiff.mp (hw hx)).1,he⟩⟩)
  rw [swap,splitL hz',add_comm]
  exact add_le_add (hl.trans (mul_le_mul_of_nonneg_right (castle sdiff_subset) ht))
    (total.trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)))

lemma quiet {f g : ℕ → ℝ} {T : ℕ} (hf : Monotone f) (hg : Monotone g)
    (hh : f T + g T < f 0 + g 0 + T*t) :
    ∃ i < T, f (i+1) ≤ f i + t ∧ g (i+1) ≤ g i + t := by
  by_contra! h
  have H (i : ℕ) (hi : i ≤ T) : f 0 + g 0 + i*t ≤ f i + g i := by
    induction i with
    | zero => simp
    | succ i ih =>
      specialize ih (by omega)
      rw [Nat.cast_add,Nat.cast_one]
      by_cases e : f (i+1) ≤ f i + t
      · linarith [h i hi e,hf (Nat.le_succ i)]
      · linarith [hg (Nat.le_succ i)]
  exact (not_le.mpr hh) (H T le_rfl)

variable [Fintype V]
lemma seed (hb : BoundedAt F b) (hb0 : 0 ≤ b) (e : G.Adj u v) (hv : v ∈ C)
    (hd : ∀ z ∈ C, 2*b+(C.card:ℝ)/10 ≤ deg G.Adj C z)
    (ht : 1 ≤ t) (ht' : t ≤ (C.card:ℝ)/100000) :
    (C.card:ℝ)/1600 ≤ (level (reach F C u v m 0) C t).card := by
  let D := reach F C u v m 0
  let A := C.filter (Turn F u v)
  let U := level D C t
  have ha : (C.card:ℝ)/12 ≤ A.card := by
    have he := choices (A:=C) hb e.symm
    change deg G.Adj C v - b - 1 ≤ (A.card:ℝ) at he
    linarith [hd v hv]
  have hl : A.card * ((C.card:ℝ)/12) ≤ count D A C := by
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
  change (C.card:ℝ)/1600 ≤ U.card
  apply le_of_mul_le_mul_left _ (show 0 < (C.card:ℝ) by linarith)
  have hn := Nat.cast_nonneg (α:=ℝ) C.card
  have hx := mul_le_mul (castle (show C \ U ⊆ C from sdiff_subset)) ht' (by linarith) hn
  nlinarith only [hx,hu',hc,total (r:=D) (A:=C) (B:=U),
    mul_le_mul_of_nonneg_right ha hn,sq_nonneg (C.card:ℝ)]

lemma expand (hb : BoundedAt F b) (hb0 : 0 ≤ b)
    (hd : ∀ z ∈ C, 2*b+(C.card:ℝ)/10 ≤ deg G.Adj C z)
    (ht : 1 ≤ t) (ht' : t ≤ (C.card:ℝ)/100000) (hm : m*C.card ≤ t*t)
    (hm' : m+1 ≤ t) (hξ : 100*t*C.card < ξ*(C.card:ℝ)^2) (cut : Cuts G C ξ)
    (hu : (C.card:ℝ)/1600 ≤ (level (reach F C u v m i) C t).card)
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
  have hl : W.card*(b+(C.card:ℝ)/10-2*t) ≤ count E W C := by
    apply row
    intro x hx
    have hx' : x ∈ U := (mem_sdiff.mp hx).1
    have h := missing hb (hw hx) (mem_filter.mp hx').2 hm ht0 ht
    change deg G.Adj C x ≤ deg E C x + b + 2*t at h
    linarith only [hd x (hw hx),h]
  have he := hle.trans (mono hu' (Subset.refl _) (fun _ _ _ _ e => e))
  have he' : count E W R ≤ count E C R := mono hw (Subset.refl _) (fun _ _ _ _ e => e)
  rw [splitR hu'] at hl
  change W.card*(b+(C.card:ℝ)/10-2*t) ≤ count E W U + count E W R at hl
  have hn : (0:ℝ) < C.card := by linarith
  have hsmall : (W.card:ℝ) ≤ 60*t := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hl,he.trans hW,he'.trans hR,mul_pos ht0 hn,mul_nonneg (Nat.cast_nonneg (α:=ℝ) W.card) hn.le,mul_le_mul_of_nonneg_right ht'
      (Nat.cast_nonneg (α:=ℝ) W.card)]
  have hc : count G.Adj U R < ξ*(C.card:ℝ)^2 := by
    rw [splitL hp]
    have h1 : count G.Adj P R ≤ count E C R :=
      mono hpc (Subset.refl _) (fun x hx y _ => all x hx y)
    have h2 : count G.Adj W R ≤ 60*t*C.card :=
      total.trans (mul_le_mul hsmall (castle sdiff_subset) (Nat.cast_nonneg _) (by positivity))
    linarith only [hξ,h1.trans hR,h2,mul_pos ht0 hn]
  have hr : ((C \ U).card:ℝ) < (C.card:ℝ)/1600 :=
    lt_of_not_ge fun h => not_le.mpr hc (cut U hu' hu h)
  rw [csub hu'] at hr
  unfold W at hsmall
  rw [csub hp] at hsmall
  change 3*(C.card:ℝ)/4 < P.card
  linarith only [hr,hsmall,ht',hn]
end Sharp.Link