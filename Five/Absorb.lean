import Five.Stitch
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link Prescription
set_option maxHeartbeats 1000000

/-- Lemma 5.2. The prescribed vertices are R.used, counted with multiplicity.
The initial output has exactly R.used + S.val as its vertex multiset.
The replacement uses precisely those vertices plus X.val. Forest records
all path components, including singletons. Its edges need not be preserved.
Mode none is (i), some s is (ii), with the two classes labelled +1 and -1. -/
theorem absorb {σ ξ ρ α : ℝ} (hs : 0 < σ) (hu : σ < 1/2) (hx : 0 < ξ)
    (hr : 0 < ρ) (ha : 0 < α) (_ha' : α < 1) :
    ∃ χ β : ℝ, 0 < χ ∧ 0 < β ∧ ∃ N : ℕ,
    ∀ (V : Type) [Fintype V] (G H : Graph V) (F : System G) (C : Finset V)
      (b : ℝ) (mode : Option (V → ℤ)), Host H G C → N ≤ C.card →
      0 ≤ b → BoundedAt F b →
      (∀ z ∈ C, 2*b+σ*C.card ≤ deg H.Adj C z) →
      CutsAt H C σ ξ → Regime H C ρ mode →
      ∀ R : Prescription F, R.used.Nodup → (R.used.card:ℝ) ≤ χ*C.card →
      allowed H R →
      ∃ S : Finset V, S ⊆ C ∧ (R.used+S.val).Nodup ∧
        (R.used.card:ℝ)+S.card ≤ α*C.card ∧ filled H R S.val ∧
        ∀ (X : Finset V) (k : ℕ), X ⊆ C → (∀ z ∈ X, z ∉ R.used+S.val) →
          Forest (onGraph F H) C k X.val → (k:ℝ) ≤ β*C.card → Balanced mode X.val →
          (R.used+(S.val+X.val)).Nodup ∧ filled H R (S.val+X.val) := by
  obtain ⟨ω,hω,L,N,hN⟩ := connectAt hs hu hx
  obtain ⟨c,d,hc,hd,M,hM⟩ := core hs hu hx
    (lt_min hr (by norm_num : (0:ℝ) < 1/100)) (show 0 < α/2 by positivity)
  let t := min (min ω c) (α/2)
  have ht : 0 < t := lt_min (lt_min hω hc) (by positivity)
  obtain ⟨Z,hZ⟩ := exists_nat_gt (2/t)
  rw [div_lt_iff₀ ht] at hZ
  refine ⟨t/(L+1),d/2,by positivity,by positivity,max (max N M) (max Z 100),?_⟩
  intro V inst G H F C b mode hH hn hb0 hb hg cut hm R hnd hsize hends
  let J := onGraph F H
  have hn' : 100 ≤ (C.card:ℝ) := by exact_mod_cast (show 100 ≤ C.card by omega)
  have hb' : BoundedAt J b := onGraph_bound hH.le hb
  have conn : Connect J C (ω*C.card) L := hN V H J C b (by omega) hb0 hb' hg cut
  have hab : Absorb J C (min ρ (1/100)) c (α/2) d :=
    hM V H J C b (by omega) hb0 hb' hg cut
  have h2 : 2 ≤ t*C.card := by
    linarith only [hZ,mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (show Z ≤ C.card by omega)) ht.le]
  have hroom : (R.used.card:ℝ)*(L+1) ≤ t*C.card := by
    rw [div_mul_eq_mul_div] at hsize
    exact (le_div_iff₀ (by positivity)).mp hsize
  have hn0 : 0 < (C.card:ℝ) := by linarith
  have he : ∃ u v, H.Adj u v := by
    obtain ⟨u,huc⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp hn0)
    have hp : 0 < deg H.Adj C u := by linarith [hg u huc,mul_pos hs hn0]
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp hp)
    exact ⟨u,v,(mem_filter.mp hv).2⟩
  obtain ⟨S,hS,hfree,hcost,hfill⟩ := stitch hH conn hab he h2 R hnd hends hroom
  let B : Finset V := ⟨R.used,hnd⟩
  have hdis : Disjoint B S := disjoint_left.mpr fun _ hz => hfree _ hz
  have eq : (B ∪ S).val = R.used+S.val := combine hdis
  have hnd' := (B ∪ S).nodup
  rw [eq] at hnd'
  refine ⟨S,hS,hnd',hcost,by simpa using hfill 0 ready_zero,?_⟩
  intro X k _ hX forest hk hbal
  have hdis' : Disjoint (B ∪ S) X := disjoint_left.mpr fun z hz h => hX z h
    (by rw [← eq];exact hz)
  have hn'' := (B ∪ S ∪ X).nodup
  rw [combine hdis',eq,add_assoc] at hn''
  refine ⟨hn'',hfill _ ?_⟩
  exact forest_ready hm hn' hb' (fun z hz => by linarith [hg z hz,mul_pos hs hn0])
    forest hbal hk hd
end Sharp.Paper
