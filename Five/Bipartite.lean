import Sharp.PairUp
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
  {x y i j a c : V} {s : V → ℤ} {M : Multiset V}

local notation "n" => (C.card:ℝ)
variable [Fintype V]
lemma Twin.generalPair (h : Twin G C s) (hx : x ∈ C) (hy : y ∈ C)
    (he : s x + s y = 0) (hb : BoundedAt F (26/100*n)) (hn : 100 ≤ n) :
    (Ticket.pair x y).good F C (1/100) := by
  refine ⟨hx,hx,hx,hy,fun _ => rfl,fun h => (h rfl).elim,?_⟩
  intro a ha c hc _ hax hcx
  let P := (C.filter (G.Adj a)).filter (G.Adj y)
  let Q := (C.filter (G.Adj c)).filter (G.Adj y)
  have hp : 44/100*n ≤ P.card := h.common ha hy (by linarith [h.alt a ha x hax])
  have hq : 44/100*n ≤ Q.card := h.common hc hy (by linarith [h.alt c hc x hcx])
  have hh : P.card * (n/10) ≤ count (fun p q => Turn F p y q) P Q := by
    apply row
    intro p hP
    have h0 : G.Adj y p := (mem_filter.mp hP).2
    have h1 := choices (A:=Q) hb h0
    have eq : Q.filter (G.Adj y) = Q := filter_true_of_mem (fun _ h => (mem_filter.mp h).2)
    unfold deg at h1
    rw [eq] at h1
    change _ ≤ ((Q.filter (Turn F p y)).card:ℝ)
    linarith only [h1,hq,hn]
  have hl : 1/100*n^2 ≤ count (fun p q => Turn F p y q) P Q := by
    linarith only [hh,mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) C.card),sq_nonneg n]
  apply hl.trans
  rw [pair_count]
  apply castle
  intro w hw
  obtain ⟨hw,ht⟩ := mem_filter.mp hw
  obtain ⟨hp,hq⟩ := mem_product.mp hw
  obtain ⟨hp,ea⟩ := mem_filter.mp (mem_filter.mp hp).1
  obtain ⟨hq,ec⟩ := mem_filter.mp (mem_filter.mp hq).1
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,ea,ec,ht⟩
end Sharp.Link
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
    {s : V → ℤ} {M T : Multiset V} {n : ℕ}

variable [Fintype V]
lemma generalSingles (ht : Twin G C s) (hb : BoundedAt F (26/100*(C.card:ℝ))) (hn : 100 ≤ (C.card:ℝ))
    (hc : ∀ x ∈ M, x ∈ C) (h : score s M = 0) : Packed F C (1/100) M.card M := by
  induction M using Multiset.strongInductionOn with
  | ih M ih =>
    induction M using Multiset.induction_on with
    | empty => exact packed_nil
    | cons x T _ =>
      rw [← Multiset.singleton_add,score_add,score_one] at h
      have hy : ∃ y ∈ T, s x + s y = 0 := by
        by_contra! hh
        have he : ∀ y ∈ T, s y = s x := by
          intro y hy
          specialize hh y hy
          rcases ht.signs x with hx|hx <;> rcases ht.signs y with he|he <;> omega
        rw [score_const he] at h
        rcases ht.signs x with hx|hx <;> rw [hx] at h <;> simp at h <;> omega
      obtain ⟨y,hy,hxy⟩ := hy
      obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem hy
      have hx := hc x (by simp)
      have hy := hc y (by simp)
      rw [← Multiset.singleton_add,score_add,score_one] at h
      have hi := ih U (by exact lt_trans (Multiset.lt_cons_self _ _) (Multiset.lt_cons_self _ _))
        (fun z hz => hc z (by simp [hz])) (by omega)
      rw [← Multiset.singleton_add,← Multiset.singleton_add y,← add_assoc]
      exact (pack_one ⟨ht.generalPair hx hy hxy hb hn,Ticket.pair_load _ _⟩ hi).more
        (by simp)

lemma balancedPack (ht : Twin G C s) (hb : BoundedAt F (26/100*(C.card:ℝ))) (hn : 100 ≤ (C.card:ℝ))
    (hf : Forest F C n M) (h : score s M = 0) : Packed F C (1/100) (2*n) M := by
  obtain ⟨S,T,rfl,hS,hT,hc,hp⟩ := cut_forest hf ht
  rw [score_add,hS,zero_add] at h
  exact (hp _ _ (generalSingles ht hb hn hc h)).more (by omega)
end Sharp.Link
