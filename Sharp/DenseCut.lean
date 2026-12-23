import Sharp.Mask
import Sharp.SparseCut
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {F : System G} {C E A B Z : Finset V}
    {s : V → ℤ} {ζ β : ℝ}
local notation "N" => (Fintype.card V : ℝ)

lemma close_twin (t : Supply F ζ β) (ht : Twin G C s) (hc : C = univ \ E)
    (hE : (E.card:ℝ) ≤ 5*ζ*N) (hC : 99/100*N ≤ C.card)
    (hd : ∀ z ∈ C, 49/100*N ≤ deg G.Adj C z) (ha : Access G C E (19/100*N))
    (hp : Plan F s E.val (2*score s univ.val)) : Hamilton F := by
  have hn := t.big
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (show (0:ℝ) < C.card by linarith))
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (show (0:ℝ) <
      (C.filter (G.Adj u)).card by change 0 < deg G.Adj C u;linarith [hd u hu]))
  obtain ⟨hv,e⟩ := mem_filter.mp hv
  let W := insert u (insert v E)
  have hw : (W.card:ℝ) ≤ 6*ζ*N := by
    unfold W;linarith only [cins u (insert v E),cins v E,hE,t.spare]
  have huw : u ∈ W := by simp [W]
  have hvw : v ∈ W := by simp [W]
  obtain ⟨S,cap,hS,hf,hsize,he,hscore,hrun⟩ := t.ready C E W s _ u v v u
    (by linarith) hd ht.cuts ht.alt ha hp
    (fun _ h => mem_insert_of_mem (mem_insert_of_mem h)) hw e e.symm hv hu huw hvw hvw huw
  obtain ⟨R,hr,hR,heq⟩ := remainder hv hu e.ne.symm hS (disjoint_right.mp hf hvw)
    (disjoint_right.mp hf huw) hsize hn
  have htot : {v}+{u}+E.val+S.val+R.val = univ.val := by
    calc
      _ = ({v}+{u}+S.val+R.val)+E.val := by ac_rfl
      _ = _ := by rw [heq,hc];exact cpartition (subset_univ E)
  have hzero : score s R.val = 0 := by
    rw [← htot,score_add (T:=R.val)] at hscore
    linarith
  have hd' : ∀ z ∈ R, 19/40*(R.card:ℝ) ≤ deg G.Adj R z := by
    intro z hz
    linarith only [deg_inside (G:=G) hr z,hR,hd z (hr hz),cfull R,hn]
  have hfit := t.twin C R s cap hr (by linarith) ht hzero hd' he
  have h := hrun R.val hfit
  rw [htot] at h
  exact h.close

set_option maxHeartbeats 800000 in
theorem almost (hd : Dense G (1/2)) (hf : BoundedAt F (N/6)) (h : Split A B Z ζ)
    (ha : Side G A B Z ζ) (hb : Side G B A Z ζ) (hab : B.card ≤ A.card)
    (hz : ζ < 1/100000)
    (tt : ∀ (H : Graph V) (J : System H), BoundedAt J (N/6) → Supply J ζ β) :
    Hamilton F := by
  let k := A.card-B.card
  have hk : A.card = B.card+k := by unfold k;omega
  have hk' : (A.card:ℝ) = B.card+(k:ℝ) := by exact_mod_cast hk
  have hk2 : (k:ℝ) ≤ 2*ζ*N := by linarith only [hk',h.upper,h.high]
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have hs := mul_le_mul_of_nonneg_right hz.le hn
  obtain ⟨T,hT,hp⟩ := balance hd h.toParts hf (by positivity) le_rfl hk
    (by linarith only [hk2,hs,hn])
  let E := Z ∪ T
  let C := univ \ E
  let H := mask G (sign A) E
  let J := thin F H
  have hE : (E.card:ℝ) ≤ 5*ζ*N := by
    have he : (T.card:ℝ) ≤ 2*k := by exact_mod_cast hp.size
    unfold E;linarith only [cunion Z T,he,hk2,h.bad]
  have hC : 99/100*N ≤ C.card := by
    unfold C;rw [ccompl];linarith only [hs,hE,hn]
  have hh (x : V) :
      19/100*N ≤ deg H.Adj C x ∧ (x ∈ C → 49/100*N ≤ deg H.Adj C x) := by
    have hz' (hx : x ∈ C) : x ∉ Z :=
      fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)
    rcases h.toParts.cases x with hx|hx
    · have he : deg G.Adj B x ≤ deg H.Adj C x + E.card :=
        mask_deg (s:=sign A) rfl (fun z hz => by rw [pos hx,h.toParts.neg hz];norm_num)
      exact ⟨by linarith only [(ha x hx).1,he,hE,hs,hn],fun g => by
        linarith only [(ha x hx).2 (hz' g),he,hE,hs,hn]⟩
    · have he : deg G.Adj A x ≤ deg H.Adj C x + E.card :=
        mask_deg (s:=sign A) rfl (fun z hz => by rw [h.toParts.neg hx,pos hz];norm_num)
      exact ⟨by linarith only [(hb x hx).1,he,hE,hs,hn],fun g => by
        linarith only [(hb x hx).2 (hz' g),he,hE,hs,hn]⟩
  have ht : Twin H C (sign A) := by
    refine ⟨mask_alt,fun x => ?_,fun x _ => mask_side h hz hC x,?_⟩
    · unfold sign;split <;> simp
    · intro z hz
      linarith only [(hh z).2 hz,cfull C,hn]
  have hplan : Plan J (sign A) E.val (2*score (sign A) univ.val) := by
    have hs' : score (sign A) univ.val = (k:ℤ) := by
      rw [← h.all,combine h.dis,score_add,score_const (a:=1) (fun _ hz => pos hz),
        score_const (a:=-1) (fun _ hz => h.toParts.neg hz)]
      change (A.card:ℤ)*1+(B.card:ℤ)*(-1) = k
      omega
    have hsub : T ⊆ E := subset_union_right
    have he := hp.plan (H:=H) (fun x hx y hy e => ⟨e,.inr ⟨hsub hx,hsub hy⟩⟩)
      (s:=sign A) (fun _ hx => pos (hT hx))
    rw [hs',← cpartition hsub]
    exact he.extra _
  exact thin_hamilton masked (close_twin (tt H J (thin_bound masked hf)) ht rfl hE hC
    (fun x hx => (hh x).2 hx) (fun x _ => (hh x).1) hplan)
end Sharp.Link