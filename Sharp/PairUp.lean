import Sharp.SplitPaths
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
    {s : V → ℤ} {M T : Multiset V} {n : ℕ}

lemma score_const {a : ℤ} (h : ∀ z ∈ M, s z = a) : score s M = M.card*a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x T ih =>
    have hx := h x (by simp)
    specialize ih (fun z hz => h z (by simp [hz]))
    rw [← Multiset.singleton_add,score_add,score_one,hx,ih,
      Multiset.card_add,Multiset.card_singleton,Nat.cast_add,Nat.cast_one]
    ring

variable [Fintype V]
lemma singles (ht : Twin G C s) (hb : BoundedAt F ((C.card:ℝ)/5)) (hn : 100 ≤ (C.card:ℝ))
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
      exact (pack_one ⟨ht.pair hx hy hxy hb hn,Ticket.pair_load _ _⟩ hi).more
        (by simp)

lemma twin_pack (ht : Twin G C s) (hb : BoundedAt F ((C.card:ℝ)/5)) (hn : 100 ≤ (C.card:ℝ))
    (hf : Forest F C n M) (h : score s M = 0) : Packed F C (1/100) (2*n) M := by
  obtain ⟨S,T,rfl,hS,hT,hc,hp⟩ := cut_forest hf ht
  rw [score_add,hS,zero_add] at h
  exact (hp _ _ (singles ht hb hn hc h)).more (by omega)
end Sharp.Link