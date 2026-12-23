import Sharp.Twins
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
    {x y i : V} {s : V → ℤ} {M T : Multiset V} {n k : ℕ}

lemma Line.sub (h : Line F C x i M) : ∀ z ∈ M, z ∈ C := by
  induction h with
  | edge hx hy => simp [hx,hy]
  | next hx _ _ ih =>
    intro z hz
    rcases Multiset.mem_add.mp hz with hh|hh
    · rwa [Multiset.mem_singleton.mp hh]
    exact ih z hh

lemma Line.last (h : Line F C x i M) (ht : Twin G C s) :
    ∃ y, 2*score s M = s x + s y ∧
      (s x + s y = 0 → ∃ r, Load F C (1/100) r M) := by
  obtain ⟨hx,hi,e,j,hj,y,hy,T,g,hM,hr⟩ := h.ends
  have h0 := score_run hr ht.alt (fun z hz => h.sub z (by rw [hM];simp [hz]))
  refine ⟨y,?_,?_⟩
  · rw [hM,score_add,score_add,score_one,score_one]
    linarith [ht.alt x hx i e]
  intro he
  rw [hM]
  exact ⟨_,ht.path hx hy hi hj he e g,Ticket.path_load e hr⟩

lemma cut_component (h : Component F C M) (ht : Twin G C s) :
    ∃ S T : Multiset V, M = S+T ∧ score s S = 0 ∧ T.card ≤ 1 ∧
      (∀ z ∈ T, z ∈ C) ∧ (S = 0 ∨ ∃ r, Load F C (1/100) r S) := by
  cases h with
  | @point x hx => exact ⟨0,{x},by simp,by simp,by simp,by simp [hx],.inl rfl⟩
  | @path x i M h =>
    obtain ⟨y,he,hl⟩ := h.last ht
    by_cases hz : s x+s y = 0
    · exact ⟨M,0,by simp,by omega,by simp,by simp,.inr (hl hz)⟩
    have hscore : score s M = s x := by
      rcases ht.signs x with ha|ha <;> rcases ht.signs y with hb|hb <;> omega
    clear he hl hz
    cases h with
    | edge hx hi e =>
      rw [score_add,score_one,score_one] at hscore
      have hh := ht.alt x hx i e
      rcases ht.signs i with ha|ha <;> omega
    | @next _ _ j S hx e line =>
      obtain ⟨z,hz,hl⟩ := line.last ht
      rw [score_add,score_one] at hscore
      exact ⟨S,{x},add_comm _ _,by omega,by simp,by simp [hx],.inr (hl (by omega))⟩

lemma Packed.more (h : Packed F C (1/100) n M) (hk : n ≤ k) :
    Packed F C (1/100) k M := by
  intro cap i he
  exact h _ _ (fun r hr => (add_le_add_right (Nat.cast_le.mpr hk) _).trans (he r hr))

lemma cut_forest (h : Forest F C n M) (ht : Twin G C s) :
    ∃ S T : Multiset V, M = S+T ∧ score s S = 0 ∧ T.card ≤ n ∧
      (∀ z ∈ T, z ∈ C) ∧ ∀ k U, Packed F C (1/100) k U → Packed F C (1/100) (k+n) (S+U) := by
  induction h with
  | nil => exact ⟨0,0,by simp,by simp,by simp,by simp,fun _ _ h => by simpa only [Nat.add_zero,zero_add] using h⟩
  | @add n M T h _ ih =>
    obtain ⟨A,B,rfl,ha,hb,hc,hd⟩ := cut_component h ht
    obtain ⟨X,Y,rfl,hx,hy,hz,hw⟩ := ih
    refine ⟨A+X,B+Y,by ac_rfl,by simp [ha,hx],by rw [Multiset.card_add];omega,?_,?_⟩
    · intro z h
      exact (Multiset.mem_add.mp h).elim (hc z) (hz z)
    intro k U hU
    rw [Nat.add_succ,add_assoc]
    rcases hd with rfl|⟨r,hr⟩
    · rw [zero_add];exact (hw k U hU).more (by omega)
    exact pack_one hr (hw k U hU)
end Sharp.Link