import Sharp.Sandwich
import Sharp.Threshold

noncomputable section
namespace Sharp

def FactorWins (d l : ℝ) := ∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
    ∀ G : Graph W, Dense G d → ∀ F : System G, BoundedAt F (l * Fintype.card W) →
    ∃ H, Factor G H ∧ Compatible F H

def FactorWinsPC (d l : ℝ) := ∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
    ∀ G : Graph W, Dense G d → ∀ (D : Type) (c : Coloring W D),
    Mono G c (l * Fintype.card W) → ∃ H, Factor G H ∧ Compatible (same G c) H

def StarWins (d l : ℝ) := ∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
    ∀ G : Graph W, Dense G d → ∀ F : System G, BoundedAt F (l * Fintype.card W) →
    Nonempty (Transitions F)

def StarWinsPC (d l : ℝ) := ∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
    ∀ G : Graph W, Dense G d → ∀ (D : Type) (c : Coloring W D),
    Mono G c (l * Fintype.card W) → Nonempty (Transitions (same G c))

variable {d l : ℝ}

lemma Wins.factor (h : Wins d l) : FactorWins d l := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro W inst hn G hd F hf
  obtain ⟨H,hH,_,hc⟩ := hN W hn G hd F hf
  exact ⟨H,hH,hc⟩

lemma FactorWins.star (h : FactorWins d l) : StarWins d l := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro W inst hn G hd F hf
  obtain ⟨H,hH,hc⟩ := hN W hn G hd F hf
  exact factor_transitions hH hc

lemma FactorWins.pc (h : FactorWins d l) : FactorWinsPC d l := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro W inst hn G hd D c hc
  exact hN W hn G hd _ fun _ _ e => (same_bound hc _ _ e).trans (sub_le_self _ zero_le_one)

lemma FactorWinsPC.star (h : FactorWinsPC d l) : StarWinsPC d l := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro W inst hn G hd D c hc
  obtain ⟨H,hH,hc⟩ := hN W hn G hd D c hc
  exact factor_transitions hH hc

lemma StarWins.pc (h : StarWins d l) : StarWinsPC d l := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro W inst hn G hd D c hc
  exact hN W hn G hd _ fun _ _ e => (same_bound hc _ _ e).trans (sub_le_self _ zero_le_one)

lemma star_pc_cap (hd : 1/2 ≤ d) (hu : d < 1) (hl : f d < l) : ¬ StarWinsPC d l := by
  obtain ⟨N,hN⟩ := weighted_all hd hu
  rintro ⟨M,hM⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((max N M : ℕ) : ℝ) (24/(l-f d)))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  have hnm : max N M < n := by exact_mod_cast h1
  have hk := (div_lt_iff₀ (sub_pos.mpr hl)).mp h2
  obtain ⟨W,inst,hw,G,D,c,hg,hc,hbad⟩ := hN n (by omega)
  apply hbad
  apply hM W (by omega) G hg D c
  intro x i
  apply (hc x i).trans
  rw [hw]
  linarith

lemma relaxed_value (hd : 1/2 ≤ d) (hu : d < 1) (P : ℝ → Prop)
    (lo : ∀ l, 0 ≤ l → l < f d → P l) (hi : ∀ l, P l → StarWinsPC d l) :
    sSup (region P) = f d := by
  have h : f d ∈ region P := ⟨(f_bounds hd hu).1.le,lo⟩
  have hb : f d ∈ upperBounds (region P) := by
    intro c hc
    by_contra! h'
    obtain ⟨l,h1,h2⟩ := exists_between h'
    exact star_pc_cap hd hu h1 (hi l (hc.2 l (h.1.trans h1.le) h2))
  exact le_antisymm (csSup_le ⟨_,h⟩ hb) (le_csSup ⟨_,hb⟩ h)

end Sharp