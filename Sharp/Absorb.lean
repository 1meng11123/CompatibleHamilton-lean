import Sharp.ExtendChain
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C B : Finset V}
    {ρ ξ α : ℝ}

def Enough (F : System G) (C : Finset V) (ρ k : ℝ) (cap : Ticket V → ℕ) :=
  ∀ r, r.good F C ρ → k ≤ cap r

def Absorb (F : System G) (C : Finset V) (ρ χ α β : ℝ) :=
  ∀ (u v x y : V), G.Adj u v → G.Adj x y → v ∈ C → y ∈ C →
    ∀ B : Finset V, u ∈ B → v ∈ B → x ∈ B → y ∈ B → (B.card:ℝ) ≤ χ*C.card →
    ∃ (S : Finset V) (cap : Ticket V → ℕ), S ⊆ C ∧ Disjoint S B ∧
      (S.card:ℝ) ≤ α*C.card ∧ Enough F C ρ (β*C.card) cap ∧
      ∀ M, Fits (Load F C ρ) cap 0 M → Run F u v y x ({v}+{y}+S.val+M)

/-- The absorber can be placed in any gap between prescribed directed edges.
χ and β are chosen before the host graph and the reserved vertices. -/
theorem absorb (hξ : 0 < ξ) (hρ : 0 < ρ) (hα : 0 < α) :
    ∃ χ β : ℝ, 0 < χ ∧ 0 < β ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V)
      (F : System G) (C : Finset V) (b : ℝ), N ≤ C.card → 0 ≤ b → BoundedAt F b →
      (∀ z ∈ C, 2*b+(C.card:ℝ)/10 ≤ deg G.Adj C z) →
      Cuts G C ξ → Absorb F C ρ χ α β := by
  obtain ⟨ω,hω,L,N,hN⟩ := join hξ
  let θ := min (1/100) (ρ/4)
  have ht : 0 < θ := lt_min (by norm_num) (by positivity)
  have ht' : θ ≤ 1/100 := min_le_left _ _
  have hr : 4*θ ≤ ρ := by linarith [show θ ≤ ρ/4 from min_le_right _ _]
  let χ := min α (min θ ω)/3
  have hχ : 0 < χ := div_pos (lt_min hα (lt_min ht hω)) (by norm_num)
  have hχ' : 3*χ ≤ α := by unfold χ;linarith [min_le_left α (min θ ω)]
  have hχ'' : 3*χ ≤ min θ ω := by unfold χ;linarith [min_le_right α (min θ ω)]
  have ht7 := pow_le_one₀ ht.le (show θ ≤ 1 by linarith) (n:=7)
  obtain ⟨β,hβ,M,hM⟩ := rounds (show 0 < θ^7 by positivity) ht7
    (show (0:ℝ) < 8+2*L by positivity) hχ
  obtain ⟨P,hP⟩ := exists_nat_gt (L/χ)
  rw [div_lt_iff₀ hχ] at hP
  refine ⟨χ,β,hχ,hβ,max (max N M) (max P 100),?_⟩
  intro W inst H J A b hn hb0 hb hd hc
  have conn : Connect J A (ω*A.card) L := hN W H J A b (by omega) hb0 hb hd hc
  have hL : (L:ℝ) ≤ χ*A.card := hP.le.trans (by
    rw [mul_comm];exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hχ.le)
  have hroom : Room J A b θ :=
    ⟨hb,hb0,hd,ht,ht',by exact_mod_cast (show 100 ≤ A.card by omega)⟩
  have hn0 := Nat.cast_nonneg (α:=ℝ) A.card
  have hcost : 2*χ*A.card ≤ min (θ*A.card) (ω*A.card) := by
    obtain ⟨h1,h2⟩ := le_min_iff.mp hχ''
    exact le_min (mul_le_mul_of_nonneg_right (by linarith) hn0) (mul_le_mul_of_nonneg_right (by linarith) hn0)
  have hsize : 2*χ*A.card ≤ α*A.card := mul_le_mul_of_nonneg_right (by linarith) hn0
  intro u v x y e g hv hy B hu hv' hx hy' hB
  obtain ⟨k,hk,hk'⟩ := hM A.card (by omega)
  have ex : ∃ z w S T cap, Chain J A B ρ u v z w S T cap ∧
      (S.card:ℝ) ≤ χ*A.card ∧ Enough J A ρ (β*A.card) cap := by
    by_cases h : (records J A ρ).Nonempty
    · obtain ⟨z,w,S,T,cap,hc,hS,hm⟩ := grow hroom conn hr h e hv hu hv' k
        (by linarith only [hB,hcost,hk])
      refine ⟨z,w,S,T,cap,hc,le_trans (by exact_mod_cast hS) hk,?_⟩
      intro r hrg
      apply hk'
      have hw : wt cap r ≤ massAt (wt cap) (records J A ρ) :=
        single_le_sum (f:=wt cap) (fun r _ => (wt_pos (cap:=cap) r).le) (mem_records.mpr hrg)
      exact (hw.trans hm).trans (mul_le_mul_of_nonneg_left record_card
        (pow_nonneg (by linarith) _))
    · refine ⟨u,v,∅,0,fun _ => 0,⟨empty_subset _,by simp,e,hv,by simp [hu],by simp [hv'],
        by simp,?_⟩,by simpa using mul_nonneg hχ.le hn0,?_⟩
      · intro M h
        cases h with
        | nil => simpa using Run.nil (F:=J) u v
        | cons _ h _ => exact False.elim ((Nat.lt_irrefl _) h)
      · intro r hr;exact (h ⟨r,mem_records.mpr hr⟩).elim
  obtain ⟨z,w,S,T,cap,h,hS,he⟩ := ex
  obtain ⟨R,hR,hdR,hrL,hrun⟩ := conn h.last g h.endC hy (S ∪ B)
    h.pen h.tip (mem_union_right _ hx) (mem_union_right _ hy')
    (by linarith only [cunion S B,hS,hB,hcost.trans (min_le_right _ _)])
  rw [disjoint_union_right] at hdR
  refine ⟨R ∪ S,cap,union_subset hR h.sub,disjoint_union_left.mpr ⟨hdR.2,h.free⟩,?_,he,?_⟩
  · linarith only [cunion R S,hS,hsize,hL,Nat.cast_le (α:=ℝ) |>.mpr hrL]
  intro M hm
  rw [combine hdR.1]
  convert (h.run M hm).cat hrun using 1
  symm
  calc
    _ = (T+{w})+M+{y}+R.val := by ac_rfl
    _ = _ := by rw [h.eq];ac_rfl
end Sharp.Link