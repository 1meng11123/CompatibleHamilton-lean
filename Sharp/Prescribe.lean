import Sharp.Plan
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {F : System G} {C E B : Finset V}
    {u v x y : V} {s : V → ℤ} {T M : Multiset V} {k : ℤ}
    {b r ρ α β χ : ℝ} {L : ℕ}

set_option maxHeartbeats 1200000 in
theorem prescribe (hp : Plan F s M k) (hm : ∀ z ∈ M, z ∈ E)
    (hE : Access G C E (b+r+3)) (hs : Alt G C s)
    (hb : BoundedAt F b) (hb0 : 0 ≤ b) (conn : Connect F C r L)
    (ha : Absorb F C ρ χ α β) (hr : r ≤ χ*C.card)
    (e : G.Adj u v) (g : G.Adj x y) (hv : v ∈ C) (hy : y ∈ C)
    (hu : u ∈ B) (hv' : v ∈ B) (hx : x ∈ B) (hy' : y ∈ B) (hEB : E ⊆ B)
    (hB : (B.card:ℝ) + M.card*((L:ℝ)+2) ≤ r) :
    ∃ (S : Finset V) (cap : Ticket V → ℕ), S ⊆ C ∧ Disjoint S B ∧
      (S.card:ℝ) ≤ α*C.card + M.card*((L:ℝ)+2) ∧ Enough F C ρ (β*C.card) cap ∧
      2*score s ({v}+{y}+M+S.val) + s x - s v = k ∧
      ∀ U, Fits (Load F C ρ) cap 0 U → Run F u v y x ({v}+{y}+M+S.val+U) := by
  induction hp generalizing u v B with
  | nil =>
    simp only [Multiset.card_zero,Nat.cast_zero,zero_mul,add_zero] at hB ⊢
    obtain ⟨S,cap,hS,hf,hc,he,h⟩ := ha u v x y e g hv hy B hu hv' hx hy' (hB.trans hr)
    have h0 := h 0 (.nil 0)
    rw [add_zero] at h0
    refine ⟨S,cap,hS,hf,hc,he,score_run h0 hs ?_,h⟩
    intro z hz
    simp only [Multiset.mem_add,Multiset.mem_singleton,mem_val] at hz
    rcases hz with (rfl|rfl)|hz
    · exact hv
    · exact hy
    · exact hS hz
  | @add i j P T k hp _ ih =>
    have hi := hm i (Multiset.mem_add.mpr (.inl hp.ends.1))
    have hj := hm j (Multiset.mem_add.mpr (.inl hp.ends.2))
    have hn : (1:ℝ) ≤ P.card := by
      exact_mod_cast Multiset.card_pos.mpr (show P ≠ 0 by
        intro he;have h := hp.ends.1;rw [he] at h;simp at h)
    rw [Multiset.card_add,Nat.cast_add] at hB
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
    have hh : (B.card:ℝ)+2+L+T.card*((L:ℝ)+2) ≤ r := by
      linarith only [hB,mul_le_mul_of_nonneg_right hn (by linarith : (0:ℝ) ≤ L+2)]
    have hbr : (B.card:ℝ)+2 ≤ r := by
      linarith [show (0:ℝ) ≤ T.card*((L:ℝ)+2) by positivity]
    obtain ⟨a,haC,haB,c,hcC,hcB,ea,ec,hpath⟩ := extend_strip (B:=B) (C:=C)
      hp hb hb0 (by linarith [hE i hi]) (by linarith [hE j hj])
    let D := insert c (insert a B)
    have hD : (D.card:ℝ) ≤ B.card+2 := by
      unfold D;linarith only [cins c (insert a B),cins a B]
    have hBD : B ⊆ D := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    obtain ⟨I,hI,hf,hc,hconn⟩ := conn e ea.symm hv haC D (hBD hu) (hBD hv')
      (hBD (hEB hi)) (by simp [D]) (hD.trans hbr)
    have hI' : (I.card:ℝ) ≤ L := Nat.cast_le.mpr hc
    have hBD' : B ⊆ I ∪ D := hBD.trans subset_union_right
    obtain ⟨S,cap,hS,hg,hc',he,hscore,hrun⟩ := ih
      (fun z hz => hm z (Multiset.mem_add.mpr (.inr hz))) ec hcC (B:=I ∪ D)
      (hBD' (hEB hj)) (by simp [D]) (hBD' hx) (hBD' hy') (hEB.trans hBD')
      (by linarith only [hh,cunion I D,hD,hI'])
    let A := insert c ({a} : Finset V)
    have hA : A ⊆ D := insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.mpr (by simp [D]))
    have hcA : c ∉ ({a} : Finset V) := fun h => hcB (mem_insert.mpr (.inl (mem_singleton.mp h)))
    have hval : A.val = {c}+{a} := put hcA
    have hcard : (A.card:ℝ) = 2 := by unfold A;rw [card_insert_of_notMem hcA];simp
    have hdis := hf.mono_right hA
    have hdis' := hg.mono_right (union_subset_union (Subset.refl _) hA)
    have hval' : (S ∪ (I ∪ A)).val = S.val + (I.val + ({c}+{a})) := by
      rw [combine hdis',combine hdis,hval]
    refine ⟨S ∪ (I ∪ A),cap,union_subset hS (union_subset hI
      (insert_subset hcC (singleton_subset_iff.mpr haC))),?_,?_,he,?_,?_⟩
    · have ha' : Disjoint A B := by
        simp only [A,disjoint_insert_left,disjoint_singleton_left]
        exact ⟨fun h => hcB (mem_insert_of_mem h),haB⟩
      exact disjoint_union_left.mpr ⟨hg.mono_right hBD',
        disjoint_union_left.mpr ⟨hf.mono_right hBD,ha'⟩⟩
    · rw [Multiset.card_add,Nat.cast_add]
      linarith only [hc',cunion S (I ∪ A),cunion I A,hcard,hI',
        mul_le_mul_of_nonneg_right hn (by linarith : (0:ℝ) ≤ L+2)]
    · have h0 := score_run hconn hs (by
        intro z hz
        simp only [Multiset.mem_add,Multiset.mem_singleton,mem_val] at hz
        rcases hz with (rfl|rfl)|hz
        · exact hv
        · exact haC
        · exact hI hz)
      rw [hval']
      simp only [score_add,score_one] at h0 hscore ⊢
      linarith only [h0,hscore,hs c hcC j ec.symm]
    · intro U hU
      rw [hval']
      convert (hconn.cat hpath).cat (hrun U hU) using 1
      ac_rfl
end Sharp.Link