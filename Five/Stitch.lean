import Five.Weave
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link Prescription
set_option maxHeartbeats 900000
variable {V : Type} {G H : Graph V} {F : System G} {C : Finset V}
  {ρ ω χ α β : ℝ} {L : ℕ}
local notation "n" => (C.card:ℝ)

/-- In the nonempty cases there is one distinguished gap. Its two
boundary edges are in H even when some prescribed edges are outside. -/
lemma stitch (hH : Host H G C) (hc : Connect (onGraph F H) C (ω*n) L)
    (ha : Absorb (onGraph F H) C ρ χ (α/2) β)
    (he : ∃ u v, H.Adj u v)
    (h2 : 2 ≤ min (min ω χ) (α/2)*n)
    (P : Prescription F) (hd : P.used.Nodup) (hp : allowed H P)
    (hroom : (P.used.card:ℝ)*(L+1) ≤ min (min ω χ) (α/2)*n) :
    ∃ S : Finset V, S ⊆ C ∧ (∀ z ∈ P.used, z ∉ S) ∧
      (P.used.card:ℝ)+S.card ≤ α*n ∧
      ∀ M, Ready (onGraph F H) C ρ β M → filled H P (S.val+M) := by
  have h0 := Nat.cast_nonneg (α:=ℝ) C.card
  have lo := mul_le_mul_of_nonneg_right (min_le_left (min ω χ) (α/2)) h0
  have hi := mul_le_mul_of_nonneg_right (min_le_right (min ω χ) (α/2)) h0
  let B : Finset V := ⟨P.used,hd⟩
  have go (u v a b : V) (R : List (Segment F))
      (hR : ∀ p ∈ R, Internal H p) (e : H.Adj u v) (g : H.Adj a b)
      (hu : u ∈ P.used) (hv : v ∈ P.used) (ha' : a ∈ P.used) (hb : b ∈ P.used)
      (hr : ∀ z ∈ vertices R, z ∈ P.used) (hn : R.length ≤ P.used.card)
      (hfill : ∀ T, Gaps (onGraph F H) u v R a b T → filled H P T) :
      ∃ S : Finset V, S ⊆ C ∧ (∀ z ∈ P.used, z ∉ S) ∧
        (P.used.card:ℝ)+S.card ≤ α*n ∧
        ∀ M, Ready (onGraph F H) C ρ β M → filled H P (S.val+M) := by
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hn)
      (Nat.cast_nonneg (α:=ℝ) L)
    have hm : (B.card:ℝ)+R.length*L ≤ min ω χ*n := by
      change (P.used.card:ℝ)+R.length*L ≤ _
      linarith only [hx,hroom,lo]
    obtain ⟨S,hS,hs,hle,h⟩ := weave hH hc ha R hR e g hu hv ha' hb hr hm
    exact ⟨S,hS,fun _ hz h' => disjoint_left.mp hs h' hz,by linarith only [hle,hx,hroom,hi],
      fun M hM => hfill _ (h M hM)⟩
  cases P with
  | empty =>
    obtain ⟨u,v,e⟩ := he
    let A : Finset V := {v,u}
    have heq : A.val = {v}+{u} := by rw [show A = insert v {u} from rfl,put (by simp [e.ne.symm])];rfl
    have hcA : (A.card:ℝ) = 2 := by simp [A,e.ne.symm]
    obtain ⟨S,cap,hs,hd',hl,hcap,h⟩ := ha u v v u e e.symm (hH.inside e.symm)
      (hH.inside e) A (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
      (by linarith only [hcA,h2,lo,mul_le_mul_of_nonneg_right (min_le_right ω χ) h0])
    have haC : A ⊆ C := insert_subset (hH.inside e.symm) (singleton_subset_iff.mpr (hH.inside e))
    refine ⟨A ∪ S,union_subset haC hs,by simp [used],?_,?_⟩
    · simp only [used,Multiset.card_zero,Nat.cast_zero,zero_add]
      linarith only [h2,hi,hl,cunion A S,hcA]
    intro M hM
    have hr : Run (onGraph F H) u v u v ((A ∪ S).val+M) := by
      rw [combine hd'.symm,heq]
      exact h M (hM _ hcap)
    refine ⟨u,v,e,hr,?_,ambient hH.le hr⟩
    intro h0
    have hx : u ∈ (A ∪ S).val+M := by simp [A]
    rw [h0] at hx
    simp at hx
  | ring p R =>
    obtain ⟨⟨e,g⟩,hr⟩ := hp
    obtain ⟨hx,hi',hj,hy⟩ := p.ends
    apply go p.j p.y p.x p.i R hr g e
    · exact Multiset.mem_add.mpr (.inl hj)
    · exact Multiset.mem_add.mpr (.inl hy)
    · exact Multiset.mem_add.mpr (.inl hx)
    · exact Multiset.mem_add.mpr (.inl hi')
    · exact fun _ hz => Multiset.mem_add.mpr (.inr hz)
    · simp only [used,Multiset.card_add];exact (length_le R).trans (Nat.le_add_left _ _)
    · exact fun _ h => ring_ok hH.le h
  | path p R q =>
    obtain ⟨e,g,hr⟩ := hp
    obtain ⟨_,_,hj,hy⟩ := p.ends
    obtain ⟨hx,hi',_⟩ := q.ends
    apply go p.j p.y q.x q.i R hr e g
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hj)))
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hy)))
    · exact Multiset.mem_add.mpr (.inr hx)
    · exact Multiset.mem_add.mpr (.inr hi')
    · exact fun _ hz => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hz)))
    · simp only [used,Multiset.card_add];have := length_le R;omega
    · exact fun _ h => path_ok hH.le h
end Sharp.Paper
