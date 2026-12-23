import Sharp.Double
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V} {z : V → Tag}

def restrictP (G : Graph V) (z : V → Tag) : Graph V where
  Adj x y := G.Adj x y ∧ (z x).P = 1 ∧ (z y).P = 1
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

lemma nb_degree (G : Graph V) (v : V) : (nb G v).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext
  simp

lemma sizeP (z : V → Tag) : mass z Tag.P =
    ((univ.filter (fun x => (z x).P = 1)).card:ℝ) := by
  simp [mass,Tag.P]

lemma internal_low {k r : ℕ} (hn : Fintype.card V = 3*k+1)
    (hd : ∀ x, k+r ≤ (nb G x).card) (hp : mass z Tag.P = 2*(k:ℝ)+1) :
    (2*(k:ℝ)+1)*r ≤ ∑ x, ((nb (restrictP G z) x).card:ℝ) := by
  let S := univ.filter fun x => (z x).P = 1
  have hc : S.card = 2*k+1 := by rw [sizeP] at hp; exact_mod_cast hp
  have h : ∑ x ∈ S, (r:ℝ) ≤ ∑ x, ((nb (restrictP G z) x).card:ℝ) := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro x hx
    have he : nb (restrictP G z) x = nb G x ∩ S := by
      ext y
      simp [restrictP,S,(mem_filter.mp hx).2]
    have hh := card_union_add_card_inter (nb G x) S
    have hu := card_le_univ (nb G x ∪ S)
    rw [he]
    exact Nat.cast_le.mpr (by have := hd x; omega)
  simpa [hc] using h

lemma internal_high {r : ℕ} (hm : ∀ x, (M x).card ≤ r) (hz : Legal G M z) :
    ∑ x, ((nb (restrictP G z) x).card:ℝ) ≤ mass z Tag.cP*r := by
  let H := restrictP G z
  let bill (x y : V) : ℝ := (z x).cP * (bit M x y : ℝ)
  have hnn (x y : V) : 0 ≤ bill x y := by
    apply mul_nonneg
    · exact_mod_cast (z x).local_bounds.2.2.2.2.2.2.1
    · rcases bit_cases M x y with he|he <;> simp [he]
  have hh : ∑ x, ∑ y, (if H.Adj x y then (2:ℝ) else 0) ≤
      ∑ x, ∑ y, (bill x y + bill y x) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split
    · next e =>
        obtain ⟨h,hx,hy⟩ := e
        have ex : (z x).E = 0 := by
          unfold Tag.P at hx
          unfold Tag.E
          split_ifs at * <;> omega
        have ey : (z y).E = 0 := by
          unfold Tag.P at hy
          unfold Tag.E
          split_ifs at * <;> omega
        have hle := (Tag.marks _ _ (bit_cases M x y) (bit_cases M y x) (hz x y h)).1
        rw [hx,hy,ex,ey] at hle
        norm_num at hle
        unfold bill
        exact_mod_cast hle
    · exact add_nonneg (hnn x y) (hnn y x)
  have hb : ∑ x, ∑ y, bill x y ≤ mass z Tag.cP*r := by
    unfold mass
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    simp only [bill, ← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (z x).local_bounds.2.2.2.2.2.2.1)
    simpa [bit] using (Nat.cast_le (α:=ℝ)).mpr (hm x)
  have hrow (x : V) : (∑ y, if H.Adj x y then (2:ℝ) else 0) = (nb H x).card * (2:ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp only [hrow,← sum_mul,sum_add_distrib] at hh
  rw [sum_comm (f:=fun x y => bill y x)] at hh
  change ∑ x, ((nb H x).card:ℝ) ≤ _
  linarith only [hh,hb]

theorem parity_contradiction {k r : ℕ} (hn : Fintype.card V = 3*k+1)
    (hd : ∀ x, k+r ≤ (nb G x).card) (hp : mass z Tag.P = 2*(k:ℝ)+1)
    (hm : ∀ x, (M x).card ≤ r) (hz : Legal G M z) (hr : r%2 = 1)
    (hc : mass z Tag.cP ≤ 2*(k:ℝ)+1) : False := by
  have he := le_antisymm ((internal_high hm hz).trans
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg r))) (internal_low hn hd hp)
  have he' : ∑ x, (restrictP G z).degree x = (2*k+1)*r := by
    simp_rw [nb_degree] at he
    exact_mod_cast he
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges,add_mul,one_mul,mul_assoc] at he'
  omega
end Sharp