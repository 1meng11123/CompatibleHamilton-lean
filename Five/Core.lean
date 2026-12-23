import Five.Join
import Sharp.Absorb
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
set_option maxHeartbeats 900000
variable {V : Type} {G : Graph V} {F : System G} {C B : Finset V}
  {a c p q i j k l u v x y : V} {b θ ρ ω : ℝ} {L : ℕ}
  {R : Finset (Ticket V)} {w : Ticket V → ℝ}

variable [Fintype V]
structure Slack (F : System G) (C : Finset V) (b θ : ℝ) : Prop where
  bounded : BoundedAt F b
  nonneg : 0 ≤ b
  space : ∀ {z}, z ∈ C → 2*θ*C.card ≤ deg G.Adj C z - 2*b - 2
  pos : 0 < θ
  small : θ ≤ 1/100
  big : 100 ≤ (C.card:ℝ)

lemma Slack.left (H : Slack F C b θ) {r : Ticket V} (h : r.good F C ρ) :
    2*θ*C.card ≤ ((C.filter (r.left F)).card:ℝ) := by
  by_cases e : r.i = r.x
  · have he : C.filter (r.left F) = C.filter (G.Adj r.x) := by
      ext; simp [Ticket.left,e,SimpleGraph.adj_comm (v:=r.x)]
    rw [he]
    change _ ≤ deg G.Adj C r.x
    linarith [H.space h.1,H.nonneg]
  have h' := choices (A:=C) H.bounded (h.2.2.2.2.2.1 e).1
  apply le_trans _ (show ((C.filter (Turn F r.i r.x)).card:ℝ) ≤ ((C.filter (r.left F)).card:ℝ) from ?_)
  · linarith [H.space h.1,H.nonneg]
  apply castle
  intro x hx
  obtain ⟨hc,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hc,ht.last.symm,fun _ => ht.rev⟩

lemma Slack.right (H : Slack F C b θ) {r : Ticket V} (h : r.good F C ρ)
    (hl : r.left F a) : 2*θ*C.card ≤ ((C.filter (r.right F a)).card:ℝ) := by
  have hc : r.stop ∈ C := by
    unfold Ticket.stop;split
    · exact h.1
    · exact h.2.2.2.1
  let z := if r.i = r.x then a else r.j
  have e : G.Adj r.stop z := by
    unfold z;split
    · rename_i he;rw [h.2.2.2.2.1 he];exact hl.1.symm
    · rename_i he;exact (h.2.2.2.2.2.1 he).2
  have h' := choices (A:=C) H.bounded e
  apply le_trans _ (show ((C.filter (Turn F z r.stop)).card:ℝ) ≤ ((C.filter (r.right F a)).card:ℝ) from ?_)
  · linarith [H.space hc,H.nonneg]
  apply castle
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hx,ht.last.symm,?_⟩
  unfold z at ht
  split
  · rename_i he;rw [if_pos he,h.2.2.2.2.1 he] at ht;exact ht
  · rename_i he;rw [if_neg he] at ht;exact ht

lemma Slack.both (H : Slack F C b θ) (ha : a ∈ C) (hp : G.Adj a p) (hq : G.Adj a q) :
    2*θ*C.card ≤ ((C.filter (dual F a p q)).card:ℝ) := by
  let S := C.filter (Turn F p a)
  let T := C.filter (dual F a p q)
  have hs : S ⊆ T ∪ univ.filter (F.bad a q) ∪ {q} := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    by_cases h : x = q
    · exact mem_union_right _ (mem_singleton.mpr h)
    by_cases g : F.bad a q x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨hx,ht.rev,ht.last.symm,hq,h,fun h => g (F.symm h)⟩))
  have hi := diff_bound hs
  rw [card_singleton,Nat.cast_one] at hi
  have he : deg G.Adj C a - b - 1 ≤ (S.card:ℝ) := choices H.bounded hp
  change _ ≤ (T.card:ℝ)
  linarith [H.space ha,H.bounded _ _ hq]
set_option maxHeartbeats 1200000 in
lemma buildGeneralFrame (H : Slack F C b θ) (hw : ∀ r, 0 < w r)
    (hR : R.Nonempty) (h : ∀ r ∈ R, r.good F C ρ) (ht : 4*θ ≤ ρ)
    (hB : (B.card:ℝ)+8 ≤ θ*C.card) :
    ∃ a c p q i j k l, frame a c p q i j k l ⊆ C ∧ Disjoint (frame a c p q i j k l) B ∧
      (frame a c p q i j k l).val = {l}+({k}+({j}+({i}+({q}+({p}+({c}+{a})))))) ∧
      ∃ S : Finset (Ticket V), S.Nonempty ∧ θ^7 * massAt w R ≤ massAt w S ∧
        ∀ r ∈ S, r ∈ R ∧ Usable F a c p q i j k l r := by
  have hc : C.Nonempty := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (by linarith [H.big]))
  have hθ := H.pos
  obtain ⟨a,ha,ha',R1,h1,g1,f1⟩ := pick (P:=fun r => r.left F) hw hR hθ hc
    (B:=B) (by linarith) (fun r hr => H.left (h r hr))
  let B1 := insert a B
  have d1 : (B1.card:ℝ)+7 ≤ θ*C.card := by unfold B1;linarith only [hB,cins a B]
  obtain ⟨c,hc',hcB,R2,h2,g2,f2⟩ := pick (P:=fun r => r.right F a) hw h1 hθ hc
    (B:=B1) (by linarith) (fun r hr => H.right (h r (f1 r hr).1) (f1 r hr).2)
  let B2 := insert c B1
  have d2 : (B2.card:ℝ)+6 ≤ θ*C.card := by unfold B2;linarith only [d1,cins c B1]
  have hac : a ≠ c := by rintro rfl;exact hcB (mem_insert_self _ _)
  have hpairs (r) (hr : r ∈ R2) :
      4*θ*(C.card:ℝ)^2 ≤ (((C ×ˢ C).filter (r.pairs F a c)).card:ℝ) := by
    obtain ⟨hr,hc⟩ := f2 r hr
    obtain ⟨hr,hl⟩ := f1 r hr
    exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans
      ((h r hr).2.2.2.2.2.2 a ha c hc' hac hl.1 hc.1)
  obtain ⟨p,hp,hpB,q,hq,hqB,R3,h3,g3,f3⟩ := pickPair (B:=B2) hw h2 hθ hc
    (by linarith) hpairs
  let B3 := insert q (insert p B2)
  have d3 : (B3.card:ℝ)+4 ≤ θ*C.card := by
    unfold B3;linarith only [d2,cins q (insert p B2),cins p B2]
  obtain ⟨r0,hr0⟩ := id h3
  have hap : G.Adj a p := (f3 r0 hr0).2.1
  have hcq : G.Adj c q := (f3 r0 hr0).2.2.1
  obtain ⟨i,hi,hiB,R4,h4,g4,f4⟩ := pick (B:=B3) (P:=fun r => dual F a p r.x) hw h3 hθ hc
    (by linarith only [d3]) (by
      intro r hr
      have hr := (f3 r hr).1
      exact H.both ha hap (f1 r (f2 r hr).1).2.1)
  let B4 := insert i B3
  have d4 : (B4.card:ℝ)+3 ≤ θ*C.card := by unfold B4;linarith only [d3,cins i B3]
  obtain ⟨j,hj,hjB,R5,h5,g5,f5⟩ := pick (B:=B4) (P:=fun r => dual F p a (r.tail p q)) hw h4 hθ hc
    (by linarith only [d4]) (by
      intro r hr
      have hr := (f4 r hr).1
      exact H.both hp hap.symm (r.ends (f3 r hr).2.2.2).1)
  let B5 := insert j B4
  have d5 : (B5.card:ℝ)+2 ≤ θ*C.card := by unfold B5;linarith only [d4,cins j B4]
  obtain ⟨k,hk,hkB,R6,h6,g6,f6⟩ := pick (B:=B5) (P:=fun r => dual F c q r.stop) hw h5 hθ hc
    (by linarith only [d5]) (by
      intro r hr
      have hr := (f5 r hr).1
      have hr := (f4 r hr).1
      have hr := (f3 r hr).1
      exact H.both hc' hcq (f2 r hr).2.1)
  let B6 := insert k B5
  have d6 : (B6.card:ℝ)+1 ≤ θ*C.card := by unfold B6;linarith only [d5,cins k B5]
  obtain ⟨l,hl,hlB,R7,h7,g7,f7⟩ := pick (B:=B6) (P:=fun r => dual F q c (r.head p q)) hw h6 hθ hc
    (by linarith only [d6]) (by
      intro r hr
      have hr := (f6 r hr).1
      have hr := (f5 r hr).1
      have hr := (f4 r hr).1
      exact H.both hq hcq.symm (r.ends (f3 r hr).2.2.2).2)
  simp only [B1,B2,B3,B4,B5,B6,mem_insert,not_or] at hcB hpB hqB hiB hjB hkB hlB
  refine ⟨a,c,p,q,i,j,k,l,?_,?_,?_,R7,h7,?_,?_⟩
  · simp only [frame,insert_subset_iff,singleton_subset_iff];exact ⟨hl,hk,hj,hi,hq,hp,hc',ha⟩
  · simp only [frame,disjoint_insert_left,disjoint_singleton_left]
    tauto
  · unfold frame
    repeat' rw [put (by simp only [mem_insert,mem_singleton,not_or];tauto)]
    rfl
  · have hu := g1
    have hu := (mul_le_mul_of_nonneg_left hu hθ.le).trans g2
    have hu := (mul_le_mul_of_nonneg_left hu hθ.le).trans g3
    have hu := (mul_le_mul_of_nonneg_left hu hθ.le).trans g4
    have hu := (mul_le_mul_of_nonneg_left hu hθ.le).trans g5
    have hu := (mul_le_mul_of_nonneg_left hu hθ.le).trans g6
    have hu := (mul_le_mul_of_nonneg_left hu hθ.le).trans g7
    linarith only [hu]
  · intro r hr
    obtain ⟨hr,t7⟩ := f7 r hr
    obtain ⟨hr,t6⟩ := f6 r hr
    obtain ⟨hr,t5⟩ := f5 r hr
    obtain ⟨hr,t4⟩ := f4 r hr
    obtain ⟨hr,t3⟩ := f3 r hr
    obtain ⟨hr,t2⟩ := f2 r hr
    obtain ⟨hr,t1⟩ := f1 r hr
    exact ⟨hr,t1,t2,t3.2.2,t4,t5,t6,t7⟩
set_option maxHeartbeats 1500000 in
lemma growGeneral (H : Slack F C b θ) (conn : Connect F C ω L) (ht : 4*θ ≤ ρ)
    (hR : (records F C ρ).Nonempty) (e : G.Adj u v) (hv : v ∈ C)
    (hu : u ∈ B) (hv' : v ∈ B) (n : ℕ)
    (hB : (B.card:ℝ) + n*(8+2*L) ≤ min (θ*C.card) ω) :
    ∃ x y S T cap, Chain F C B ρ u v x y S T cap ∧ S.card ≤ n*(8+2*L) ∧
      massAt (wt cap) (records F C ρ) ≤
        (1-θ^7/2)^n * ((records F C ρ).card:ℝ) := by
  induction n with
  | zero =>
    refine ⟨u,v,∅,0,fun _ => 0,⟨empty_subset _,by simp,e,hv,by simp [hu],by simp [hv'],
      by simp,?_⟩,by simp,by simp [massAt,wt]⟩
    intro M h
    cases h with
    | nil => simpa using Run.nil (F:=F) u v
    | cons _ h _ => exact False.elim ((Nat.lt_irrefl _) h)
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one] at hB
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg _
    obtain ⟨x,y,S,T,cap,h,hS,hcap⟩ := ih (by linarith)
    have hS' : (S.card:ℝ) ≤ n*(8+2*(L:ℝ)) := by exact_mod_cast hS
    let A := S ∪ B
    have hA : (A.card:ℝ)+8+2*L ≤ min (θ*C.card) ω := by
      unfold A;linarith only [hS',cunion S B,hB]
    obtain ⟨h1,h2⟩ := le_min_iff.mp hA
    obtain ⟨a,c,p,q,i,j,k,l,hd,hf,he,R,hr,hm,hok⟩ :=
      buildGeneralFrame (B:=A) H (wt_pos (cap:=cap)) hR (fun _ hr => mem_records.mp hr) ht
        (by linarith)
    let D := frame a c p q i j k l
    have hD : D.card ≤ 8 := frame_size _ _ _ _ _ _ _ _
    have hD' : (D.card:ℝ) ≤ 8 := by exact_mod_cast hD
    obtain ⟨r0,hr0⟩ := hr
    have w := (hok r0 hr0).2
    have hdi : i ∈ D := by simp [D,frame]
    have hdj : j ∈ D := by simp [D,frame]
    have hdk : k ∈ D := by simp [D,frame]
    have ha : a ∈ D := by simp [D,frame]
    have hc : c ∈ D := by simp [D,frame]
    have hp : p ∈ D := by simp [D,frame]
    have hq : q ∈ D := by simp [D,frame]
    have hl : l ∈ D := by simp [D,frame]
    obtain ⟨I,hI,hi,hi',ri⟩ := conn w.P.1.first.symm w.C.1.first.symm (hd hdj) (hd hdk)
      (D ∪ A) (mem_union_left _ hp) (mem_union_left _ hdj) (mem_union_left _ hc)
      (mem_union_left _ hdk) (by linarith only [cunion D A,hD',h2,hL])
    have hi'' : (I.card:ℝ) ≤ L := by exact_mod_cast hi'
    obtain ⟨J,hJ,hj,hj',rj⟩ := conn h.last w.A.1.first.symm h.endC (hd hdi)
      (I ∪ (D ∪ A)) (by simp only [mem_union];exact .inr (.inr h.pen))
      (by simp only [mem_union];exact .inr (.inr h.tip))
      (mem_union_right _ (mem_union_left _ ha)) (mem_union_right _ (mem_union_left _ hdi))
      (by linarith only [cunion I (D ∪ A),cunion D A,hD',h2,hi'',hL])
    have hf' : Disjoint D (S ∪ B) := hf
    have hi0 : Disjoint I (D ∪ (S ∪ B)) := hi
    have hj0 : Disjoint J (I ∪ (D ∪ (S ∪ B))) := hj
    simp only [disjoint_union_right] at hf' hi0 hj0
    let S' := J ∪ (I ∪ (D ∪ S))
    let T' := T+({y}+{i}+J.val)+({a}+{p}+({j}+{k}+I.val)+{c}+{q})
    refine ⟨q,l,S',T',bump cap (chosenIn R),⟨union_subset hJ (union_subset hI (union_subset hd h.sub)),
      ?_,w.Q.1.first.symm,hd hl,by simp [S',hq],by simp [S',hl],?_,?_⟩,?_,?_⟩
    · simp only [S',disjoint_union_left];exact ⟨hj0.2.2.2,hi0.2.2,hf'.2,h.free⟩
    · have hi1 : Disjoint I (D ∪ S) := disjoint_union_right.mpr ⟨hi0.1,hi0.2.1⟩
      have hj1 : Disjoint J (I ∪ (D ∪ S)) := disjoint_union_right.mpr
        ⟨hj0.1,disjoint_union_right.mpr ⟨hj0.2.1,hj0.2.2.1⟩⟩
      unfold S' T'
      rw [combine hj1,combine hi1,combine hf'.1]
      change D.val = _ at he
      rw [he]
      calc
        _ = (T+{y})+J.val+I.val+({l}+({k}+({j}+({i}+({q}+({p}+({c}+{a}))))))) := by ac_rfl
        _ = _ := by rw [h.eq];ac_rfl
    · intro M hm
      rcases peel hm with hfit|⟨r,X,Y,hR,hx,hy,rfl⟩
      · unfold T'
        convert ((h.run M hfit).cat rj).cat (w.before ri) using 1
        ac_rfl
      · unfold T'
        convert ((h.run Y hy).cat rj).cat ((hok r hR).2.after ri hx.2) using 1
        ac_rfl
    · unfold S'
      rw [Nat.succ_mul]
      have h3 := card_union_le J (I ∪ (D ∪ S))
      have h4 := card_union_le I (D ∪ S)
      have h5 := card_union_le D S
      omega
    · have hsub : R ⊆ records F C ρ := fun r h => (hok r h).1
      have hEq : (records F C ρ).filter (chosenIn R) = R := by
        ext r;rw [mem_filter];exact and_iff_right_of_imp (fun h => hsub h)
      have hm' : θ^7 * massAt (wt cap) (records F C ρ) ≤
          massAt (wt cap) ((records F C ρ).filter (chosenIn R)) := by rw [hEq];exact hm
      rw [pow_succ',mul_assoc]
      apply (contract hm').trans
      have ht' := pow_le_one₀ H.pos.le (show θ ≤ 1 by linarith [H.small]) (n:=7)
      exact mul_le_mul_of_nonneg_left hcap (by linarith)
end Sharp.Link

namespace Sharp.Paper
open Link
variable {σ ξ ρ α : ℝ}
/-- The absorber can be placed in any gap between prescribed directed edges.
χ and β are chosen before the host graph and the reserved vertices. -/
theorem core (hσ : 0 < σ) (hu : σ < 1/2) (hξ : 0 < ξ) (hρ : 0 < ρ) (hα : 0 < α) :
    ∃ χ β : ℝ, 0 < χ ∧ 0 < β ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V)
      (F : System G) (C : Finset V) (b : ℝ), N ≤ C.card → 0 ≤ b → BoundedAt F b →
      (∀ z ∈ C, 2*b+σ*C.card ≤ deg G.Adj C z) →
      CutsAt G C σ ξ → Absorb F C ρ χ α β := by
  obtain ⟨ω,hω,L,N,hN⟩ := connectAt hσ hu hξ
  let θ := min (min (1/100) (σ/4)) (ρ/4)
  have ht : 0 < θ := lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  have ht' : θ ≤ 1/100 := (min_le_left _ _).trans (min_le_left _ _)
  have hσθ : θ ≤ σ/4 := (min_le_left _ _).trans (min_le_right _ _)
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
  obtain ⟨Z,hZ⟩ := exists_nat_gt (4/σ)
  rw [div_lt_iff₀ hσ] at hZ
  refine ⟨χ,β,hχ,hβ,max (max N M) (max P (max Z 100)),?_⟩
  intro W inst H J A b hn hb0 hb hd hc
  have conn : Connect J A (ω*A.card) L := hN W H J A b (by omega) hb0 hb hd hc
  have hL : (L:ℝ) ≤ χ*A.card := hP.le.trans (by
    rw [mul_comm];exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hχ.le)
  have hroom : Slack J A b θ :=
    ⟨hb,hb0,fun {z} hz => by
      linarith only [hd z hz,hZ,mul_le_mul_of_nonneg_right hσθ (Nat.cast_nonneg (α:=ℝ) A.card),
        mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (show Z ≤ A.card by omega)) hσ.le],
      ht,ht',by exact_mod_cast (show 100 ≤ A.card by omega)⟩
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
    · obtain ⟨z,w,S,T,cap,hc,hS,hm⟩ := growGeneral hroom conn hr h e hv hu hv' k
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
end Sharp.Paper
