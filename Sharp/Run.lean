import Sharp.Density
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} {G : Graph V} {F : System G} {a b c d x y : V}
    {S T : Multiset V}

structure Turn (F : System G) (a b c : V) : Prop where
  first : G.Adj a b
  last : G.Adj b c
  ne : a ≠ c
  ok : ¬ F.bad b a c

lemma Turn.rev (h : Turn F a b c) : Turn F c b a :=
  ⟨h.last.symm,h.first.symm,h.ne.symm,fun e => h.ok (F.symm e)⟩

/-- Traversal from arc ab to arc cd, recording the centres of the turns
with multiplicity. Simplicity is checked on the total multiset. -/
inductive Run (F : System G) : V → V → V → V → Multiset V → Prop
  | nil (a b : V) : Run F a b a b 0
  | step {a b x c d : V} {T} : Turn F a b x → Run F b x c d T →
      Run F a b c d ({b} + T)

lemma Turn.run (h : Turn F a b c) : Run F a b b c {b} := by
  simpa using Run.step h (Run.nil b c)

lemma Run.cat (h : Run F a b c d S) (g : Run F c d x y T) :
    Run F a b x y (S+T) := by
  induction h with
  | nil => simpa
  | step e _ ih => rw [add_assoc]; exact .step e (ih g)

lemma Run.rev (h : Run F a b c d S) : Run F d c b a S := by
  induction h with
  | nil => exact .nil _ _
  | step e _ ih => rw [add_comm]; exact ih.cat e.rev.run

inductive Trace (r : V → V → V → Prop) : V → V → V → V → Multiset V → Prop
  | nil (a b : V) : Trace r a b a b 0
  | step {a b x c d : V} {T} : r a b x → Trace r b x c d T →
      Trace r a b c d ({b} + T)

lemma Trace.mono {r s : V → V → V → Prop} (h : Trace r a b c d S)
    (f : ∀ i j k, j ∈ S → r i j k → s i j k) : Trace s a b c d S := by
  induction h with
  | nil => exact .nil _ _
  | step e _ ih =>
    exact .step (f _ _ _ (by simp) e)
      (ih (fun i j k h => f i j k (by simp [h])))

def chosen (F : System G) (p q : V → V) (i j k : V) :=
  Turn F i j k ∧ p j = i ∧ q j = k

lemma Run.label (h : Run F a b c d S) (hn : S.Nodup) :
    ∃ p q, Trace (chosen F p q) a b c d S := by
  induction h with
  | nil => exact ⟨id,id,.nil _ _⟩
  | @step a b x c d T e _ ih =>
    rw [Multiset.singleton_add,Multiset.nodup_cons] at hn
    obtain ⟨p,q,h⟩ := ih hn.2
    refine ⟨Function.update p b a,Function.update q b x,
      .step (x:=x) ⟨e,by simp,by simp⟩ (h.mono ?_)⟩
    intro i j k hj he
    have hj' : j ≠ b := by rintro rfl; exact hn.1 hj
    simpa [chosen,hj'] using he

variable {p q : V → V}
lemma Trace.turns (h : Trace (chosen F p q) a b c d S) :
    ∀ v ∈ S, Turn F (p v) v (q v) := by
  induction h with
  | nil => simp
  | step e _ ih =>
    intro v hv
    rcases Multiset.mem_add.mp hv with he|he
    · rw [Multiset.mem_singleton.mp he,e.2.1,e.2.2];exact e.1
    exact ih v he

lemma Trace.prev (h : Trace (chosen F p q) a b c d S) (hd : p d = c) :
    p b = a ∧ ∀ v ∈ S, p (q v) = v := by
  induction h with
  | nil => exact ⟨hd,by simp⟩
  | step e _ ih =>
    refine ⟨e.2.1,?_⟩
    intro v hv
    rcases Multiset.mem_add.mp hv with he|he
    · rw [Multiset.mem_singleton.mp he,e.2.2]; exact (ih hd).1
    exact (ih hd).2 v he

lemma Trace.forward (h : Trace (chosen F p q) a b c d S) (H : Graph V)
    (he : ∀ v, H.Adj v (q v)) : ∀ v ∈ S, H.Reachable b v := by
  induction h with
  | nil => simp
  | @step a b x c d T e _ ih =>
    intro v hv
    rcases Multiset.mem_add.mp hv with h'|h'
    · rw [Multiset.mem_singleton.mp h']
    have hbx := he b
    rw [e.2.2] at hbx
    exact hbx.reachable.trans (ih v h')

theorem Run.close [Fintype V] (h : Run F a b a b univ.val) : Hamilton F := by
  obtain ⟨p,q,h⟩ := h.label univ.nodup
  have hturn (v : V) := h.turns v (by simp)
  have hstart : p b = a := by
    have hn : b ∈ (univ : Finset V).val := by simp
    generalize (univ : Finset V).val = T at h hn
    cases h with
    | nil => simp at hn
    | step e _ => exact e.2.1
  have hpq : Function.LeftInverse p q := fun v => (h.prev hstart).2 v (by simp)
  have hqp : Function.RightInverse p q := hpq.rightInverse_of_surjective
    (Finite.surjective_of_injective hpq.injective)
  let H : Graph V := {
    Adj := fun v u => u = p v ∨ u = q v
    symm := by
      constructor
      intro v u he
      rcases he with rfl|rfl
      · exact Or.inr (hqp v).symm
      · exact Or.inl (hpq v).symm
    loopless := by
      constructor
      intro v h
      exact h.elim (hturn v).first.symm.ne (hturn v).last.ne }
  have hreach (v : V) := h.forward H (fun _ => Or.inr rfl) v (by simp)
  letI : Nonempty V := ⟨b⟩
  refine ⟨H,⟨?_,?_⟩,⟨fun v w => (hreach v).symm.trans (hreach w)⟩,?_⟩
  · intro v u he
    rcases he with rfl|rfl
    · exact (hturn v).first.symm
    · exact (hturn v).last
  · intro v
    have he : nb H v = {p v,q v} := by ext; simp [H]
    rw [he,card_pair (hturn v).ne]
  · intro v u w hu hw he
    rcases hu with rfl|rfl <;> rcases hw with rfl|rfl
    · exact (F.valid he).2.2 rfl
    · exact (hturn v).ok he
    · exact (hturn v).rev.ok he
    · exact (F.valid he).2.2 rfl
end Sharp