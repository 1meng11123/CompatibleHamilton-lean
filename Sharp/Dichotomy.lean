import Sharp.Divide
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {A B : Finset V} {ζ a : ℝ}
local notation "N" => (Fintype.card V : ℝ)

lemma own_count (hd : Dense G (1/2)) (h : Parts A B) (ha : 0 < a)
    (hc : count G.Adj A B ≤ 30*a*N^2) :
    A.card*(N/2)-40*a*N^2 ≤ count G.Adj A A := by
  have hh := row (A:=A) (fun x _ => univ_deg hd x)
  rw [splitR (subset_univ A),← h.other] at hh
  linarith only [hh,hc,mul_nonneg ha.le (sq_nonneg N)]

lemma cross_count (ha : 0 < a) (hu : (A.card:ℝ) ≤ (1/2+4*a)*N)
    (hc : (1/4-30*a)*N^2 ≤ count G.Adj A B) :
    A.card*(N/2)-40*a*N^2 ≤ count G.Adj A B := by
  linarith only [hc,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)),
    mul_nonneg ha.le (sq_nonneg N)]

/-- Stability with a simultaneous reassignment of the exceptional set. -/
theorem dichotomy (hn : 0 < N) (hz : 0 < ζ) (hz' : ζ < 1/1000)
    (ha : a = ζ^2/10000) (hd : Dense G (1/2)) (hf : ¬ Large G a a) :
    ∃ A B Z, Split A B Z ζ ∧
      ((Side G A A Z ζ ∧ Side G B B Z ζ) ∨
       (Side G A B Z ζ ∧ Side G B A Z ζ ∧ B.card ≤ A.card)) := by
  have ha' : 0 < a := by rw [ha];positivity
  have hs : 4*a ≤ ζ/4 := by rw [ha];nlinarith
  unfold Large at hf
  push Not at hf
  obtain ⟨X,Y,hx,hy,h⟩ := hf
  rw [← graph_count] at h
  let D := univ \ X
  have hp : Parts X D := ⟨disjoint_sdiff_self_right,union_sdiff_of_subset (subset_univ _)⟩
  have hu := outside_bound ha' hn hd hx hy h (by linarith)
  have hD : (D.card:ℝ) ≤ (1/2+4*a)*N := by
    linarith only [hp.sum,hx,mul_pos ha' hn]
  have h1 : (1/2-ζ/4)*N ≤ X.card := by
    linarith only [hx,mul_le_mul_of_nonneg_right hs hn.le,mul_pos ha' hn]
  have h2 : (1/2-ζ/4)*N ≤ D.card := by
    linarith only [hp.sum,hu,mul_le_mul_of_nonneg_right hs hn.le]
  rcases cut_witness ha' hn hd hx hy h (by linarith) with hl|hl
  · have hg : count G.Adj D X ≤ 30*a*N^2 := by rw [count_symm];exact hl
    obtain ⟨P,Q,Z,hp',hb,hP,hQ,hX,hY⟩ := improve hd hz hz' hp hp h1 h2
      (few hn hz ha hu (own_count hd hp ha' hl)) (few hn hz ha hD (own_count hd hp.flip ha' hg))
    exact ⟨P,Q,Z,hp',.inl ⟨hX.move hz' hb hP,hY.move hz' hb hQ⟩⟩
  · have hg : (1/4-30*a)*N^2 ≤ count G.Adj D X := by rw [count_symm];exact hl
    change _ ≤ count G.Adj X D at hl
    obtain ⟨P,Q,Z,hp',hb,hP,hQ,hX,hY⟩ := improve hd hz hz' hp hp.flip h1 h2
      (few hn hz ha hD (cross_count ha' hu hl)) (few hn hz ha hu (cross_count ha' hD hg))
    have h3 := hX.move hz' hb hQ
    have h4 := hY.move hz' hb hP
    rcases le_total Q.card P.card with h|h
    · exact ⟨P,Q,Z,hp',.inr ⟨h3,h4,h⟩⟩
    exact ⟨Q,P,Z,hp'.flip,.inr ⟨h4,h3,h⟩⟩
end Sharp.Link