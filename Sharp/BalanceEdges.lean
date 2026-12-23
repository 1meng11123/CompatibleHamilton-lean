import Sharp.Pave
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {F : System G} {A B : Finset V}
    {k : ℕ} {b : ℝ}
local notation "N" => (Fintype.card V : ℝ)

/-- The imbalance can be met exactly, without a final deletion. -/
theorem balance (hd : Dense G (1/2)) (ha : Parts A B)
    (hb : BoundedAt F b) (hb0 : 0 ≤ b) (hb' : b ≤ N/6)
    (hk : A.card = B.card+k) (hsmall : (k:ℝ) ≤ N/1000) :
    ∃ S ⊆ A, Paved F S k := by
  by_cases he : k = 0
  · subst k;exact ⟨∅,empty_subset _,.nil⟩
  have hk' : (A.card:ℝ) = B.card + (k:ℝ) := by exact_mod_cast hk
  have hk0 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  let T := A.filter fun x => b+10*k < deg G.Adj A x
  have ht : T ⊆ A := filter_subset _ _
  have hi (x) (h : x ∈ T) : b+10*k < deg G.Adj A x := (mem_filter.mp h).2
  by_cases hh : k ≤ T.card
  · obtain ⟨R,hr,hc⟩ := exists_subset_card_eq hh
    have h := stars (k:=k) hb hb0 (fun x hx => hi x (hr hx)) (hr.trans ht) Paved.nil
      (empty_subset _) (by simp) (by omega) (by rw [hc,card_empty,Nat.cast_zero];linarith)
    simpa using h
  have ht' : (T.card:ℝ) < k := Nat.cast_lt.mpr (by omega)
  by_cases h2 : k ≤ 2*T.card
  · have h := stars hb hb0 hi ht Paved.nil (empty_subset _) (by simp) h2
      (by rw [card_empty,Nat.cast_zero];linarith)
    simpa using h
  let J := A \ T
  have hmin (x) (_hx : x ∈ J) : (k:ℝ)/2-T.card ≤ deg G.Adj J x := by
    have hu := split_degree hd A x
    rw [← ha.other,split_deg ht] at hu
    unfold J
    linarith only [hu,hk',ha.sum,deg_le (r:=G.Adj) (C:=T) x,deg_le (r:=G.Adj) (C:=B) x]
  have hmax (x) (hx : x ∈ J) : deg G.Adj J x ≤ b+10*k := by
    apply (deg_sub sdiff_subset x).trans
    exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  have hr : 2*(T.card:ℝ) ≤ k := by exact_mod_cast (show 2*T.card ≤ k by omega)
  have hr' : ((k-2*T.card:ℕ):ℝ) = k-2*(T.card:ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨S,hs,hm⟩ := many_edges (k:=k-2*T.card) (by linarith) hmin hmax
    (by linarith) (by linarith) (by unfold J;rw [csub ht];linarith [ha.sum])
  have hs' : (S.card:ℝ) ≤ 2*(k:ℝ) := by
    exact_mod_cast (show S.card ≤ 2*k by rw [hm.size];omega)
  have h := stars (k:=2*T.card) hb hb0 hi ht hm.paved (hs.trans sdiff_subset)
    (disjoint_sdiff_self_right.mono_right hs) le_rfl (by rw [Nat.cast_mul,Nat.cast_ofNat];linarith)
  rwa [Nat.sub_add_cancel (by omega : 2*T.card ≤ k)] at h
end Sharp.Link