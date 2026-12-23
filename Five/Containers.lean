import Sharp.ArcCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link
variable {V : Type} [Fintype V] {G : Graph V} {h q : ℝ}
local notation "n" => (Fintype.card V : ℝ)

def Independent (G : Graph V) (I : Finset V) :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y

/-- Each branch deletes all neighbours of one selected vertex.
The low-degree remainder is itself small. No fingerprint error is needed. -/
lemma containers (hn : 0 < n) (hq : 0 < q)
    (hd : ∀ U : Finset V, h*n ≤ U.card → q*n^2 ≤ ordered G U U / 2)
    (r : ℕ) (A : Finset V) (hA : (A.card:ℝ) < r*(q*n)) :
    ∃ R : Finset (Finset V), R.card ≤ (Fintype.card V+1)^r ∧
      (∀ T ∈ R, (T.card:ℝ) < h*n) ∧
      ∀ I ⊆ A, Independent G I → ∃ T ∈ R, I ⊆ T := by
  induction r generalizing A with
  | zero => simp at hA; exact (not_lt_of_ge (Nat.cast_nonneg _) hA).elim
  | succ r ih =>
    let T := A.filter fun x => deg G.Adj A x < q*n
    have ht : (T.card:ℝ) < h*n := by
      by_contra! he
      have hh := hd T he
      rw [← graph_count] at hh
      have hi : Link.count G.Adj T T ≤ Link.count G.Adj T A :=
        Link.mono (Subset.refl _) (filter_subset _ _) fun _ _ _ _ e => e
      have hj : Link.count G.Adj T A ≤ T.card*(q*n) :=
        Link.cap fun _ hx => (mem_filter.mp hx).2.le
      have hu : (T.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
      linarith only [hh,hi,hj,mul_le_mul_of_nonneg_right hu (mul_pos hq hn).le,
        mul_pos hq (sq_pos_of_pos hn)]
    let B := A \ T
    let D (x : V) := A \ A.filter (G.Adj x)
    have hs (x : V) (hx : x ∈ B) : ((D x).card:ℝ) < r*(q*n) := by
      obtain ⟨ha,ht⟩ := mem_sdiff.mp hx
      have he : q*n ≤ deg G.Adj A x := le_of_not_gt fun h => ht (mem_filter.mpr ⟨ha,h⟩)
      unfold D
      rw [csub (filter_subset _ _)]
      rw [Nat.cast_add,Nat.cast_one] at hA
      unfold deg at he
      linarith
    choose! R hr using fun x hx => ih (D x) (hs x hx)
    refine ⟨insert T (B.biUnion R),?_,?_,?_⟩
    · apply (card_insert_le _ _).trans
      have he := card_biUnion_le_card_mul B R ((Fintype.card V+1)^r)
        (fun x hx => (hr x hx).1)
      have h1 : 1 ≤ (Fintype.card V+1)^r := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ,mul_comm ((Fintype.card V+1)^r),add_mul,one_mul]
      exact Nat.add_le_add (he.trans (Nat.mul_le_mul_right _ (card_le_univ _))) h1
    · intro U hu
      rcases mem_insert.mp hu with rfl|hu
      · exact ht
      obtain ⟨x,hx,hu⟩ := mem_biUnion.mp hu
      exact (hr x hx).2.1 U hu
    intro I hi hind
    by_cases e : I ⊆ T
    · exact ⟨T,mem_insert_self _ _,e⟩
    obtain ⟨x,hx,hxt⟩ := not_subset.mp e
    have hB : x ∈ B := mem_sdiff.mpr ⟨hi hx,hxt⟩
    have hd' : I ⊆ D x := fun y hy => mem_sdiff.mpr
      ⟨hi hy,fun h => hind x hx y hy (mem_filter.mp h).2⟩
    obtain ⟨U,hu,hI⟩ := (hr x hB).2.2 I hd' hind
    exact ⟨U,mem_insert_of_mem (mem_biUnion.mpr ⟨x,hB,hu⟩),hI⟩

def samples (V : Type) [Fintype V] (m : ℕ) := (univ : Finset V).powersetCard m

/-- External hypergeometric tail bound invoked in main.tex line 544.
Hoeffding for sampling without replacement, Bardenet–Maillard Prop. 1.2,
applied to the indicator of T. Uniform subsets, counts before division. -/
axiom hypergeometric (V : Type) [Fintype V] (T : Finset V) (m : ℕ)
    (hm : 0 < m) (hu : m ≤ Fintype.card V) (a : ℝ) (ha : 0 < a) :
    (((samples V m).filter fun S =>
      ((T.card:ℝ)/Fintype.card V+a)*m ≤ (S ∩ T).card).card:ℝ) ≤
      Real.exp (-2*m*a^2) * (samples V m).card

def badSamples (G : Graph V) (m : ℕ) (t : ℝ) :=
  (samples V m).filter fun S => ∃ I ⊆ S, Independent G I ∧ t*m < I.card

lemma sample_bound {ν : ℝ} {m : ℕ} (hm : 0 < m) (hu : m ≤ Fintype.card V)
    (hv : 0 < ν) (hq : 0 < q)
    (hd : ∀ U : Finset V, h*n ≤ U.card → q*n^2 ≤ ordered G U U / 2)
    (r : ℕ) (hr : 1 < r*q) :
    ((badSamples G m (h+ν)).card:ℝ) ≤
      (n+1)^r * Real.exp (-2*m*ν^2) * (samples V m).card := by
  have hn : 0 < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨R,hR,ht,hi⟩ := containers hn hq hd r univ (by
    rw [card_univ];linarith only [mul_lt_mul_of_pos_right hr hn])
  let E (T : Finset V) := (samples V m).filter fun S =>
    ((T.card:ℝ)/n+ν)*m ≤ (S ∩ T).card
  have he : badSamples G m (h+ν) ⊆ R.biUnion E := by
    intro S hs
    obtain ⟨hs,I,his,hind,hbig⟩ := mem_filter.mp hs
    obtain ⟨T,hT,hIT⟩ := hi I (subset_univ _) hind
    refine mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨hs,?_⟩⟩
    have hl := (div_lt_iff₀ hn).mpr (ht T hT)
    linarith only [castle (subset_inter his hIT),hbig,
      mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg (α:=ℝ) m)]
  apply (castle he).trans
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=R) (t:=E)))
  rw [Nat.cast_sum,mul_assoc]
  have hR' : (R.card:ℝ) ≤ (n+1)^r := by exact_mod_cast hR
  apply le_trans (sum_le_sum (s:=R) (fun T _ => hypergeometric V T m hm hu ν hv))
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hR' (by positivity)

end Sharp.Paper
