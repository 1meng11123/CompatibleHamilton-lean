import Sharp.Dichotomy
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {A S T U : Finset V} {m k : ℕ} {D r : ℝ}

inductive Matching (G : Graph V) : ℕ → Finset V → Prop
  | nil : Matching G 0 ∅
  | edge {m : ℕ} {S : Finset V} {x y : V} : G.Adj x y → x ∉ S → y ∉ S →
      Matching G m S → Matching G (m+1) (insert x (insert y S))

lemma Matching.size (h : Matching G m S) : S.card = 2*m := by
  induction h with
  | nil => simp
  | edge e hx hy _ ih =>
    rw [card_insert_of_notMem (by simp [hx,e.ne]),card_insert_of_notMem hy,ih];omega

lemma one_neighbor {x : V} (h : ∀ y ∈ A, y = x) : (A.card:ℝ) ≤ 1 := by
  have he : A ⊆ {x} := fun _ hy => mem_singleton.mpr (h _ hy)
  simpa using castle he

lemma pair_bound {x y : V} (hD : 2 ≤ D)
    (hx : deg G.Adj U x ≤ D) (hy : deg G.Adj U y ≤ D)
    (h : ∀ a ∈ U, ∀ b ∈ U, G.Adj x a → G.Adj y b → a = b) :
    deg G.Adj U x + deg G.Adj U y ≤ D := by
  by_cases h1 : (U.filter (G.Adj x)).Nonempty
  · by_cases h2 : (U.filter (G.Adj y)).Nonempty
    · obtain ⟨a,ha⟩ := h1
      obtain ⟨b,hb⟩ := h2
      obtain ⟨ha,e⟩ := mem_filter.mp ha
      obtain ⟨hb,g⟩ := mem_filter.mp hb
      have hl : deg G.Adj U x ≤ 1 := one_neighbor (x:=b) fun z hz =>
        h z (mem_filter.mp hz).1 b hb (mem_filter.mp hz).2 g
      have hr : deg G.Adj U y ≤ 1 := one_neighbor (x:=a) fun z hz =>
        (h a ha z (mem_filter.mp hz).1 e (mem_filter.mp hz).2).symm
      linarith
    rw [not_nonempty_iff_eq_empty] at h2
    simpa [deg,h2] using hx
  rw [not_nonempty_iff_eq_empty] at h1
  simpa [deg,h1] using hy

lemma match_count (h : Matching G m S) (hd : Disjoint S U) (hD : 2 ≤ D)
    (hu : ∀ x ∈ S, deg G.Adj U x ≤ D)
    (hne : ∀ T, T ⊆ S ∪ U → ¬ Matching G (m+1) T) :
    count G.Adj S U ≤ m*D := by
  induction h with
  | nil => simp [count]
  | @edge m S x y e hx hy h ih =>
    rw [disjoint_insert_left,disjoint_insert_left] at hd
    have hi := ih hd.2.2 (fun z hz => hu z (by simp [hz])) (by
      intro T ht hg
      have hxt : x ∉ T := fun h => by have := ht h;simp [hx,hd.1] at this
      have hyt : y ∉ T := fun h => by have := ht h;simp [hy,hd.2.1] at this
      apply hne _ _ (.edge e hxt hyt hg)
      rw [insert_union,insert_union];exact insert_subset_insert x (insert_subset_insert y ht))
    have hh := pair_bound (G:=G) hD (hu x (by simp)) (hu y (by simp)) (by
      intro a ha b hb ea eb
      by_contra hab
      have ha' : a ∉ S := disjoint_right.mp hd.2.2 ha
      have hb' : b ∉ S := disjoint_right.mp hd.2.2 hb
      have hxb : x ≠ b := by rintro rfl;exact hd.1 hb
      have hay : a ≠ y := by rintro rfl;exact hd.2.1 ha
      apply hne _ _ (.edge ea (by simp [e.ne,hxb,hx]) (by simp [hay,hab,ha'])
        (.edge eb hy hb' h))
      simp only [insert_subset_iff]
      exact ⟨by simp,by simp [ha],by simp,by simp [hb],fun _ hz => by simp [hz]⟩)
    unfold count at hi ⊢
    rw [sum_insert (by simp [e.ne,hx]),sum_insert hy,Nat.cast_add,Nat.cast_one]
    linarith

theorem many_edges (hD : 2 ≤ D) (hd : ∀ x ∈ A, r ≤ deg G.Adj A x)
    (hu : ∀ x ∈ A, deg G.Adj A x ≤ D) (_hr : 0 ≤ r)
    (hk : (k:ℝ) ≤ 2*r) (ha : 2*D+2*k < (A.card:ℝ)) :
    ∃ S ⊆ A, Matching G k S := by
  let P := (range (k+1)).filter fun m => ∃ S ⊆ A, Matching G m S
  have hp : P.Nonempty := ⟨0,mem_filter.mpr ⟨by simp,∅,empty_subset _,.nil⟩⟩
  let m := P.max' hp
  obtain ⟨hm,S,hs,h⟩ := mem_filter.mp (show m ∈ P from max'_mem _ _)
  rw [mem_range] at hm
  by_cases he : m = k
  · exact ⟨S,hs,he ▸ h⟩
  exfalso
  have hl : (m:ℝ) < k := Nat.cast_lt.mpr (by omega)
  have hne (T) (ht : T ⊆ A) (h : Matching G (m+1) T) : False := by
    have hi : m+1 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),T,ht,h⟩
    exact Nat.not_succ_le_self m (le_max' P _ hi)
  let U := A \ S
  have hh : ∀ x ∈ U, r ≤ deg G.Adj S x := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    apply (hd x hx).trans
    apply castle
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨?_,e⟩
    by_contra hn'
    exact hne _ (insert_subset hx (insert_subset hy hs)) (.edge e hn hn' h)
  have hi := match_count h (show Disjoint S U from disjoint_sdiff_self_right) hD
    (fun x hx => (deg_sub sdiff_subset x).trans (hu x (hs hx))) (by
      intro T ht;exact hne T (ht.trans (union_subset hs sdiff_subset)))
  rw [count_symm] at hi
  have hw := (row hh).trans hi
  unfold U at hw
  rw [csub hs,h.size,Nat.cast_mul,Nat.cast_ofNat] at hw
  have hpos : 0 < r := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith only [hw,mul_lt_mul_of_pos_right (hl.trans_le hk) (by linarith : 0 < D),
    mul_lt_mul_of_pos_right ha hpos,mul_lt_mul_of_pos_right hl hpos]
end Sharp.Link