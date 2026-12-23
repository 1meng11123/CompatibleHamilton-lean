import Sharp.Pick
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C B : Finset V}
  {a c p q i j k l : V} {b θ ρ : ℝ} {R : Finset (Ticket V)} {w : Ticket V → ℝ}

def frame (a c p q i j k l : V) : Finset V :=
  {l,k,j,i,q,p,c,a}

structure Usable (F : System G) (a c p q i j k l : V) (r : Ticket V) : Prop where
  left : r.left F a
  right : r.right F a c
  mid : r.middle F p q
  A : dual F a p r.x i
  P : dual F p a (r.tail p q) j
  C : dual F c q r.stop k
  Q : dual F q c (r.head p q) l

lemma Usable.before {r} {M : Multiset V} (h : Usable F a c p q i j k l r)
    (e : Run F p j k c M) :
    Run F i a q l ({a}+{p}+M+{c}+{q}) :=
  (((h.A.1.run.cat h.P.1.rev.run).cat e).cat h.C.1.run).cat h.Q.1.rev.run

lemma Usable.after {r} {M T : Multiset V} (h : Usable F a c p q i j k l r)
    (e : Run F p j k c M) (ht : r.payload F T) :
    Run F i a q l ({a}+{p}+M+{c}+{q}+T) := by
  obtain ⟨X,Y,rfl,hx,hy⟩ := ht a c p q h.left h.right h.mid
  convert (((((h.A.2.run.cat hx).cat h.C.2.rev.run).cat e.rev).cat
    h.P.2.run).cat hy).cat h.Q.2.rev.run using 1
  ac_rfl

set_option maxHeartbeats 1200000 in
lemma buildFrame [Fintype V] (H : Room F C b θ) (hw : ∀ r, 0 < w r)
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
end Sharp.Link