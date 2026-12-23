import Sharp.Criterion
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Cross
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V}
    {m : ℕ} {L R X Y U Z : Finset V}

/-- Quantitative Hall estimate after the deletion and marking losses. -/
lemma arithmetic {x y u z m : ℝ} (hm : 0 < m) (hy : y ≤ m) (hz : z ≤ m)
    (hx : x ≤ y) (hu : u ≤ z) (hx0 : 0 ≤ x) (hu0 : 0 ≤ u)
    (hxz : 0 < z → x ≤ 47/100*m) (huy : 0 < y → u ≤ 47/100*m)
    (hxu : 0 < u → x ≤ 6/100*m) (hux : 0 < x → u ≤ 6/100*m)
    (hc : y*(z-6/100*m) ≤ ((y-x)+(z-u))*(41/100*m)) :
    x+y+u+z ≤ 2*m := by
  by_contra! h
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have h2 : x+u ≤ 47/100*m := by
    rcases hx0.eq_or_lt with he|he
    · linarith [huy hy0]
    rcases hu0.eq_or_lt with he'|he'
    · linarith [hxz hz0]
    linarith [hxu he',hux he]
  have h3 : y+z > 153/100*m := by linarith
  linarith only [hc,mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hz),
    mul_lt_mul_of_pos_right h hm,mul_lt_mul_of_pos_right h3 hm,
    mul_le_mul_of_nonneg_right hy hm.le,sq_pos_of_pos hm]

def Across (G : Graph V) (L R : Finset V) (m : ℕ) :=
  ∀ x ∈ L, ((R \ nb G x).card:ℝ) ≤ 6/100*m

def Blocked (G : Graph V) (M : V → Finset V) (X Y U Z : Finset V) :=
  ∀ x ∈ Y, ∀ z ∈ Z, G.Adj x z →
    (x ∉ X ∧ z ∈ M x) ∨ (z ∉ U ∧ x ∈ M z)

lemma zero_cap (ha : Across G R L m) (hm : ∀ v, ((M v).card:ℝ) ≤ 41/100*m)
    (hxy : X ⊆ Y) (hyl : Y ⊆ L) (hzr : Z ⊆ R)
    (hb : Blocked G M X Y U Z) (z : V) (hz : z ∈ Z) :
    (X.card:ℝ) ≤ 47/100*m ∧ (z ∈ U → (X.card:ℝ) ≤ 6/100*m) := by
  have hs : X ⊆ (L \ nb G z) ∪ M z := by
    intro x hx
    by_cases e : G.Adj z x
    · exact mem_union_right _ (((hb x (hxy hx) z hz e.symm).resolve_left fun h => h.1 hx).2)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hyl (hxy hx),fun h => e (mem_nb.mp h)⟩)
  constructor
  · have h := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
    rw [Nat.cast_add] at h
    linarith [hm z,ha z (hzr hz)]
  · intro hu
    apply le_trans _ (ha z (hzr hz))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    refine mem_sdiff.mpr ⟨hyl (hxy hx),?_⟩
    intro e
    rcases hb x (hxy hx) z hz (mem_nb.mp e).symm with h|h
    · exact h.1 hx
    · exact h.1 hu

def pay (M : V → Finset V) (X : Finset V) (x y : V) : ℝ :=
  if x ∉ X ∧ y ∈ M x then 1 else 0

omit [Fintype V] in
lemma total_pay (hm : ∀ v, ((M v).card:ℝ) ≤ 41/100*m) (hxy : X ⊆ Y) (Z : Finset V) :
    (∑ x ∈ Y, ∑ z ∈ Z, pay M X x z) ≤ (Y.card-(X.card:ℝ))*(41/100*m) := by
  have h : (∑ x ∈ Y, ∑ z ∈ Z, pay M X x z) ≤
      ∑ x ∈ Y, if x ∉ X then (41:ℝ)/100*m else 0 := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ X
    · simp [pay,hx]
    simp only [pay,hx,not_false_eq_true,true_and,if_true,sum_boole]
    exact (Nat.cast_le.mpr (card_le_card (show Z.filter (· ∈ M x) ⊆ M x from
      fun _ hh => (mem_filter.mp hh).2))).trans (hm x)
  rw [← sum_filter,show Y.filter (· ∉ X) = Y \ X by ext; simp,
    sum_const,nsmul_eq_mul,card_sdiff_of_subset hxy,Nat.cast_sub (card_le_card hxy)] at h
  exact h

lemma cross_bound (hpos : 0 < m) (hl : L.card = m) (hr : R.card = m)
    (ha : Across G L R m) (ha' : Across G R L m)
    (hm : ∀ v, ((M v).card:ℝ) ≤ 41/100*m)
    (hxy : X ⊆ Y) (hyl : Y ⊆ L) (huz : U ⊆ Z) (hzr : Z ⊆ R)
    (hb : Blocked G M X Y U Z) : X.card+Y.card+U.card+Z.card ≤ 2*m := by
  have hb' : Blocked G M U Z X Y := fun z hz x hx e => (hb x hx z hz e.symm).symm
  have left := zero_cap ha' hm hxy hyl hzr hb
  have right := zero_cap ha hm huz hzr hyl hb'
  have hh : (X.card:ℝ)+Y.card+U.card+Z.card ≤ 2*m := by
    apply arithmetic (by exact_mod_cast hpos)
      (by exact_mod_cast (card_le_card hyl).trans_eq hl)
      (by exact_mod_cast (card_le_card hzr).trans_eq hr)
      (by exact_mod_cast card_le_card hxy) (by exact_mod_cast card_le_card huz)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro h; obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by exact_mod_cast h)
      exact (left z hz).1
    · intro h; obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Y.card by exact_mod_cast h)
      exact (right x hx).1
    · intro h; obtain ⟨z,hz⟩ := card_pos.mp (show 0 < U.card by exact_mod_cast h)
      exact (left z (huz hz)).2 hz
    · intro h; obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by exact_mod_cast h)
      exact (right x (hxy hx)).2 hx
    · have hc (x : V) (hx : x ∈ Y) : Z.card-6/100*(m:ℝ) ≤
          ∑ z ∈ Z, (pay M X x z + pay M U z x) := by
        have he : Z \ nb G x ⊆ R \ nb G x := sdiff_subset_sdiff hzr (Subset.refl _)
        have he' := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)).trans (ha x (hyl hx))
        have h1 : ∑ z ∈ Z, (if G.Adj x z then (1:ℝ) else 0) ≤
            ∑ z ∈ Z, (pay M X x z + pay M U z x) := by
          apply sum_le_sum
          intro z hz
          unfold pay
          by_cases h : G.Adj x z
          · rcases hb x hx z hz h with h'|h' <;> simp [h,h'] <;> split <;> norm_num
          · simp only [if_neg h]; split_ifs <;> norm_num
        rw [sum_boole,show Z.filter (G.Adj x) = Z ∩ nb G x by ext; simp] at h1
        have hz : ((Z \ nb G x).card:ℝ) + (Z ∩ nb G x).card = Z.card := by
          exact_mod_cast card_sdiff_add_card_inter Z (nb G x)
        linarith
      have hs := sum_le_sum hc
      simp only [sum_const,nsmul_eq_mul,sum_add_distrib] at hs
      rw [sum_comm (f:=fun x z => pay M U z x)] at hs
      linarith only [hs,total_pay hm hxy Z,total_pay hm huz Y]
  exact_mod_cast hh
end Sharp.Cross