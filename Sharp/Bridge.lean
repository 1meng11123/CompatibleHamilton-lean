import Sharp.Expansion
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C : Finset V}
  {u v x y z : V} {m t b ξ ω : ℝ} {T : ℕ}

def Connect (F : System G) (C : Finset V) (r : ℝ) (L : ℕ) :=
  ∀ {u v x y : V}, G.Adj u v → G.Adj x y → v ∈ C → y ∈ C →
    ∀ B : Finset V, u ∈ B → v ∈ B → x ∈ B → y ∈ B → (B.card:ℝ) ≤ r →
    ∃ S : Finset V, S ⊆ C ∧ Disjoint S B ∧ S.card ≤ L ∧
      Run F u v y x ({v} + {y} + S.val)

lemma combine {A B : Finset V} (h : Disjoint A B) :
    (A ∪ B).val = A.val + B.val := by
  rw [← disjUnion_eq_union A B h];rfl
lemma put {A : Finset V} {x : V} (h : x ∉ A) :
    (insert x A).val = {x} + A.val := by
  rw [← cons_eq_insert x A h,cons_val,Multiset.singleton_add]

variable [Fintype V]

lemma wide (hb : BoundedAt F b) (hb0 : 0 ≤ b) (e : G.Adj u v) (hv : v ∈ C)
    (hd : ∀ z ∈ C, 2*b+(C.card:ℝ)/10 ≤ deg G.Adj C z)
    (ht : 1 ≤ t) (ht' : t ≤ (C.card:ℝ)/100000) (hm : m*C.card ≤ t*t)
    (hm' : m+1 ≤ t) (hξ : 100*t*C.card < ξ*(C.card:ℝ)^2) (cut : Cuts G C ξ)
    (hT : 2*(C.card:ℝ) < T*t) :
    3*(C.card:ℝ)/4 < (level (reach F C u v m T) C (b+t)).card := by
  let f (s : ℝ) (i : ℕ) : ℝ := (level (reach F C u v m i) C s).card
  have hf (s) : Monotone (f s) := monotone_nat_of_le_succ (fun _ => castle inc)
  have he (s) : f s T ≤ C.card := castle level_sub
  have hz (s) : 0 ≤ f s 0 := Nat.cast_nonneg _
  obtain ⟨i,hi,h1,h2⟩ := quiet (T:=T) (t:=t) (hf t) (hf (b+t))
    (by linarith [he t,he (b+t),hz t,hz (b+t)])
  apply lt_of_lt_of_le _ (hf (b+t) hi.le)
  apply expand hb hb0 hd ht ht' hm hm' hξ cut
  · exact (seed hb hb0 e hv hd ht ht').trans (hf t (Nat.zero_le _))
  · rw [csub inc];exact sub_le_iff_le_add'.mpr h1
  · rw [csub inc];exact sub_le_iff_le_add'.mpr h2

lemma bridge (hb : BoundedAt F b) (hb0 : 0 ≤ b)
    (hw : ∀ {u v}, G.Adj u v → v ∈ C →
      3*(C.card:ℝ)/4 < (level (reach F C u v m T) C (b+t)).card)
    (ht : m+1 ≤ t) (hn : t ≤ (C.card:ℝ)/100000) (hm : ω + 2*T + 4 < m) :
    Connect F C ω (2*T+3) := by
  intro u v x y e g hv hy B hu hv' hx hy' hB
  let D := reach F C u v m T
  let E := reach F C x y m T
  let U := level D C (b+t)
  let P := level E C (b+t)
  have hip : (B.card:ℝ) < (U ∩ P).card := by
    have hc : ((U ∪ P).card:ℝ) + (U ∩ P).card = U.card + (P.card:ℝ) := by
      exact_mod_cast card_union_add_card_inter U P
    have h := castle (show U ∪ P ⊆ C from union_subset level_sub level_sub)
    have h1 : 3*(C.card:ℝ)/4 < U.card := hw e hv
    have h2 : 3*(C.card:ℝ)/4 < P.card := hw g hy
    linarith [Nat.cast_nonneg (α:=ℝ) T,Nat.cast_nonneg (α:=ℝ) C.card]
  obtain ⟨z,hz,hzb⟩ := avoiding hip
  obtain ⟨hz1,hz2⟩ := mem_inter.mp hz
  have hzc := (mem_filter.mp hz1).1
  have hA : (B.card:ℝ) < (C.filter (flip D z)).card :=
    lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α:=ℝ) T]) (mem_filter.mp hz1).2
  obtain ⟨a,ha,ha'⟩ := avoiding hA
  have he : D a z := (mem_filter.mp ha).2
  obtain ⟨S,hs,hsb,hzs,hsc,hr⟩ := he.2 B
    (by linarith [Nat.cast_nonneg (α:=ℝ) T]) hu hv' ha' hzb
  let B' := S ∪ B
  have hsc' : (S.card:ℝ) ≤ T+1 := by exact_mod_cast hsc
  have hB' : (B'.card:ℝ)+T < m := by
    unfold B';linarith [cunion S B]
  have hQ : (B'.card:ℝ) < (preds E F C z a).card := by
    have hh : C.filter (flip E z) ⊆ preds E F C z a ∪ univ.filter (F.bad z a) ∪ {a} := by
      intro w hw
      obtain ⟨hc,hd⟩ := mem_filter.mp hw
      change E w z at hd
      by_cases h : w = a
      · exact mem_union_right _ (mem_singleton.mpr h)
      by_cases g : F.bad z a w
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨hc,hd,hd.1,he.1.symm,h,fun h => g (F.symm h)⟩))
    have hi := diff_bound hh
    rw [card_singleton,Nat.cast_one] at hi
    have hp : b+t ≤ ((C.filter (flip E z)).card:ℝ) := (mem_filter.mp hz2).2
    linarith [hb _ _ he.1.symm,Nat.cast_nonneg (α:=ℝ) T]
  obtain ⟨w,hw,hw'⟩ := avoiding hQ
  obtain ⟨_,hw,hturn⟩ := mem_filter.mp hw
  obtain ⟨R,hrc,hrb,hzr,hcr,hr'⟩ := hw.2 B' hB' (mem_union_right _ hx)
    (mem_union_right _ hy') hw' (by simp [B',hzs,hzb])
  rw [show B' = S ∪ B from rfl,disjoint_union_right] at hrb
  have hz' : z ∉ S ∪ R := by simp [hzs,hzr]
  refine ⟨insert z (S ∪ R),insert_subset hzc (union_subset hs hrc),
    disjoint_insert_left.mpr ⟨hzb,disjoint_union_left.mpr ⟨hsb,hrb.2⟩⟩,?_,?_⟩
  · rw [card_insert_of_notMem hz',card_union_of_disjoint hrb.1.symm];omega
  · rw [put hz',combine hrb.1.symm]
    convert (hr.cat hturn.rev.run).cat hr'.rev using 1
    ac_rfl
end Sharp.Link