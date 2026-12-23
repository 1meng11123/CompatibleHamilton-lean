import Sharp.Rounding

noncomputable section
namespace Sharp

theorem no_pc {d l a : ℝ} (ho : Obstructions d a) (hl : a < l) : ¬ WinsPC d l := by
  obtain ⟨K,_,N,hN⟩ := ho
  rintro ⟨M,hM⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((max N M : ℕ) : ℝ) (K/(l-a)))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  have hnm : max N M < n := by exact_mod_cast h1
  have hk := (div_lt_iff₀ (sub_pos.mpr hl)).mp h2
  obtain ⟨W,inst,hw,G,D,c,hd,hc,hbad⟩ := hN n ((le_max_left _ _).trans hnm.le)
  have hw' : M ≤ Fintype.card W := hw.symm ▸ (le_max_right N M).trans hnm.le
  obtain ⟨H,hH,_,hcomp⟩ := hM W hw' G hd D c (by
    intro x i
    apply (hc x i).trans
    rw [hw]
    linarith)
  exact hbad ⟨H,hH,hcomp⟩

theorem pc_cap {d a : ℝ} (ho : Obstructions d a) (ha : 0 ≤ a) :
    a ∈ upperBounds (region (WinsPC d)) := by
  intro c hc
  by_contra! h
  obtain ⟨l,hal,hlc⟩ := exists_between h
  exact no_pc ho hal (hc.2 l (ha.trans hal.le) hlc)

theorem subset_pc (d : ℝ) : region (Wins d) ⊆ region (WinsPC d) :=
  fun _ hc => ⟨hc.1,fun l hl hl' => transfer (hc.2 l hl hl')⟩

/-- Equation eq:upper, with the boundedness hypotheses for real suprema. -/
theorem upper {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    mu d ≤ muPC d ∧ muPC d ≤ f d := by
  have hb := pc_cap (extremal hd hu) (f_bounds hd hu).1.le
  exact ⟨csSup_le_csSup ⟨_,hb⟩ ⟨0,zero_region _⟩ (subset_pc d),
    csSup_le ⟨0,zero_region _⟩ hb⟩

theorem lower_of_region {d a : ℝ} (hd : 1/2 ≤ d) (hu : d < 1)
    (ha : a ∈ region (Wins d)) : a ≤ mu d := by
  have hb := pc_cap (extremal hd hu) (f_bounds hd hu).1.le
  exact le_csSup ⟨f d,fun _ h => hb (subset_pc d h)⟩ ha

def Conclusion (d : ℝ) := mu d = f d ∧ muPC d = f d ∧ Obstructions d (f d)

theorem close {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1)
    (h : ∀ l, 0 ≤ l → l < f d → Wins d l) : Conclusion d := by
  have hl := lower_of_region hd hu (a:=f d) ⟨(f_bounds hd hu).1.le,h⟩
  obtain ⟨h1,h2⟩ := upper hd hu
  exact ⟨le_antisymm (h1.trans h2) hl, le_antisymm h2 (hl.trans h1),extremal hd hu⟩

end Sharp