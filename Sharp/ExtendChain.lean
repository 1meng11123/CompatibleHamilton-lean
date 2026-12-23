import Sharp.Frame
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C B : Finset V}
  {u v x y : V} {b θ ρ ω : ℝ} {L : ℕ}

def chosenIn (R : Finset (Ticket V)) (r : Ticket V) := r ∈ R

structure Chain (F : System G) (C B : Finset V) (ρ : ℝ) (u v x y : V)
    (S : Finset V) (T : Multiset V) (cap : Ticket V → ℕ) : Prop where
  sub : S ⊆ C
  free : Disjoint S B
  last : G.Adj x y
  endC : y ∈ C
  pen : x ∈ S ∪ B
  tip : y ∈ S ∪ B
  eq : T+{y} = S.val+{v}
  run : ∀ M, Fits (Load F C ρ) cap 0 M → Run F u v x y (T+M)

lemma frame_size (a c p q i j k l : V) : (frame a c p q i j k l).card ≤ 8 := by
  unfold frame
  repeat' apply le_trans (card_insert_le _ _) (Nat.succ_le_succ ?_)
  simp

variable [Fintype V]

set_option maxHeartbeats 1500000 in
lemma grow (H : Room F C b θ) (conn : Connect F C ω L) (ht : 4*θ ≤ ρ)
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
      buildFrame (B:=A) H (wt_pos (cap:=cap)) hR (fun _ hr => mem_records.mp hr) ht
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