import Sharp.Absorb
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C S : Finset V}
    {x i j y : V} {M T : Multiset V}

inductive Line (F : System G) (C : Finset V) : V → V → Multiset V → Prop
  | edge {x y : V} : x ∈ C → y ∈ C → G.Adj x y → Line F C x y ({x}+{y})
  | next {x i j : V} {M : Multiset V} : x ∈ C → Turn F x i j → Line F C i j M →
      Line F C x i ({x}+M)

lemma Line.ends (h : Line F C x i M) :
    x ∈ C ∧ i ∈ C ∧ G.Adj x i ∧ ∃ j ∈ C, ∃ y ∈ C, ∃ T, G.Adj j y ∧
      M = {x}+T+{y} ∧ Run F x i j y T := by
  induction h with
  | @edge x y hx hy e => exact ⟨hx,hy,e,x,hx,y,hy,0,e,by simp,.nil _ _⟩
  | @next x i j M hx e _ ih =>
    obtain ⟨hi,_,_,k,hk,y,hy,T,he,rfl,ht⟩ := ih
    exact ⟨hx,hi,e.first,k,hk,y,hy,{i}+T,he,by ac_rfl,.step e ht⟩

inductive Component (F : System G) (C : Finset V) : Multiset V → Prop
  | point {x : V} : x ∈ C → Component F C {x}
  | path {x i : V} {M : Multiset V} : Line F C x i M → Component F C M

inductive Forest (F : System G) (C : Finset V) : ℕ → Multiset V → Prop
  | nil : Forest F C 0 0
  | add {n : ℕ} {M T : Multiset V} : Component F C M → Forest F C n T →
      Forest F C (n+1) (M+T)

lemma img_tail {n : ℕ} (p : Fin (n+1) → V) (hp : Function.Injective p) :
    (univ.image p).val = {p 0} + (univ.image (fun i : Fin n => p i.succ)).val := by
  have h : univ.image p = insert (p 0) (univ.image (fun i : Fin n => p i.succ)) := by
    ext v
    simp only [mem_insert,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,rfl⟩
    · rintro (rfl|⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  rw [h,put (by simp [hp.eq_iff])]

lemma toLine {n : ℕ} (p : Fin (n+2) → V) (hp : Function.Injective p)
    (hc : ∀ i, p i ∈ C)
    (he : ∀ i j, i.val+1 = j.val → G.Adj (p i) (p j))
    (ht : ∀ i j k, i.val+1 = j.val → j.val+1 = k.val → ¬ F.bad (p j) (p i) (p k)) :
    Line F C (p 0) (p (Fin.succ 0)) (univ.image p).val := by
  induction n with
  | zero =>
    rw [img_tail p hp,img_tail (fun i : Fin 1 => p i.succ) (hp.comp (Fin.succ_injective _))]
    simp only [Finset.univ_eq_empty,Finset.image_empty,empty_val,add_zero]
    exact .edge (hc _) (hc _) (he _ _ rfl)
  | succ n ih =>
    rw [img_tail p hp]
    apply Line.next (j:=p (Fin.succ (Fin.succ 0))) (hc _)
    · exact ⟨he _ _ rfl,he _ _ rfl,fun h => (Fin.succ_ne_zero _ (hp h).symm),ht _ _ _ rfl rfl⟩
    · exact ih _ (hp.comp (Fin.succ_injective _)) (fun i => hc _)
        (fun i j h => he _ _ (congrArg Nat.succ h))
        (fun i j k h g => ht _ _ _ (congrArg Nat.succ h) (congrArg Nat.succ g))

lemma toComponent (hs : S ⊆ C) (h : PathOn F S) : Component F C S.val := by
  obtain ⟨h0,p,hp,he,hg,ht⟩ := h
  have hc (i) : p i ∈ C := hs (he ▸ mem_image_of_mem p (mem_univ i))
  have hn := card_pos.mpr h0
  generalize S.card = n at p hp he hg ht hc hn
  rw [← he]
  match n with
  | 0 => omega
  | 1 =>
    rw [img_tail p hp]
    simp only [Finset.univ_eq_empty,Finset.image_empty,empty_val,add_zero]
    exact .point (hc _)
  | n+2 => exact .path (toLine p hp hc hg ht)

lemma points {n : ℕ} (h : Forest F C n M) (hs : S ⊆ C) :
    Forest F C (n+S.card) (S.val+M) := by
  induction S using Finset.induction_on with
  | empty => simpa
  | @insert x S hx ih =>
    rw [put hx,card_insert_of_notMem hx,← add_assoc n,add_assoc ({x}:Multiset V)]
    exact .add (.point (hs (mem_insert_self _ _))) (ih (fun _ hv => hs (mem_insert_of_mem hv)))

lemma toForest {k : ℝ} (hs : S ⊆ C) (h : Cover F S k) :
    ∃ n : ℕ, (n:ℝ) ≤ k ∧ Forest F C n S.val := by
  obtain ⟨P,hp,hd,hc⟩ := h
  have hsub : P.biUnion id ⊆ S := by
    intro x hx
    obtain ⟨T,ht,he⟩ := mem_biUnion.mp hx
    exact (hp T ht).1 he
  have hf : Forest F C P.card (P.biUnion id).val := by
    clear hc hsub
    induction P using Finset.induction_on with
    | empty => simpa using Forest.nil (F:=F) (C:=C)
    | @insert T P hT ih =>
      have he := hp T (mem_insert_self _ _)
      have hdis : Disjoint T (P.biUnion id) := by
        apply disjoint_left.mpr
        intro x hx hx'
        obtain ⟨U,hu,hxu⟩ := mem_biUnion.mp hx'
        exact disjoint_left.mp (hd (mem_insert_self T P) (mem_insert_of_mem hu)
          (by rintro rfl;contradiction)) hx hxu
      rw [biUnion_insert,id_eq,combine hdis,card_insert_of_notMem hT]
      exact .add (toComponent (he.1.trans hs) he.2)
        (ih (fun _ h => hp _ (mem_insert_of_mem h)) (by
          intro x hx y hy hne;exact hd (mem_insert_of_mem hx) (mem_insert_of_mem hy) hne))
  have hw := points hf (show S \ P.biUnion id ⊆ C from sdiff_subset.trans hs)
  rw [← combine sdiff_disjoint,sdiff_union_of_subset hsub] at hw
  exact ⟨_,by rw [Nat.cast_add];exact hc,hw⟩
end Sharp.Link