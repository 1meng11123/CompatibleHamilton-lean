import Sharp.Crossings
import Sharp.Supply
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {F : System G} {C A B Z S : Finset V}
  {ζ β : ℝ} {a b x z v y : V}
local notation "N" => (Fintype.card V : ℝ)

lemma remainder (hv : v ∈ C) (hy : y ∈ C) (hne : v ≠ y) (hs : S ⊆ C)
    (hv' : v ∉ S) (hy' : y ∉ S) (hc : (S.card:ℝ) ≤ N/400) (hn : 1000 ≤ N) :
    ∃ R ⊆ C, (C.card:ℝ)-N/200 ≤ R.card ∧ {v}+{y}+S.val+R.val = C.val := by
  let W := insert v (insert y S)
  have hW : W ⊆ C := insert_subset hv (insert_subset hy hs)
  have he : W.val = {v}+{y}+S.val := by
    unfold W;rw [put (by simp [hne,hv']),put hy',add_assoc]
  have hw : (W.card:ℝ) ≤ N/200 := by
    unfold W;linarith [cins v (insert y S),cins y S]
  exact ⟨C \ W,sdiff_subset,by rw [csub hW];linarith,by
    rw [← he,add_comm];exact cpartition hW⟩

lemma sparse_path (t : Supply F ζ β) (h : Split A B Z ζ) (hs : Side G A A Z ζ)
    (ha : a ∈ A) (hx : x ∈ A) (hne : a ≠ x) (e : G.Adj a b) (g : G.Adj x z) :
    Run F b a x z A.val := by
  let C := A \ insert a (insert x Z)
  let D := A \ C
  let E := D \ ({a,x}:Finset V)
  have hc : C ⊆ A := sdiff_subset
  have hd : D ⊆ insert a (insert x Z) := by
    intro w hw
    simp only [D,C,mem_sdiff] at hw
    by_contra hn;exact hw.2 ⟨hw.1,hn⟩
  have hD : (D.card:ℝ) ≤ ζ*N+2 := by
    linarith only [castle hd,h.bad,cins a (insert x Z),cins x Z]
  have hdc : (C.card:ℝ)+(D.card:ℝ) = A.card := by
    unfold D;rw [csub hc];ring
  have hsmall := mul_le_mul_of_nonneg_right t.small.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have hn := t.big
  have hcl : 49/100*N ≤ C.card := by linarith only [hdc,hD,h.low,hsmall,hn]
  have hcu : (C.card:ℝ) ≤ 51/100*N := by linarith only [castle hc,h.upper,hsmall,hn]
  have hacc : Access G C A (19/100*N) := by
    intro w hw
    linarith only [deg_inside (G:=G) hc w,(hs w hw).1,hdc,hD,hsmall,hn]
  have hdeg : ∀ w ∈ C, 49/100*N ≤ deg G.Adj C w := by
    intro w hw
    have hz : w ∉ Z := fun h => (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_insert_of_mem h))
    linarith only [deg_inside (G:=G) hc w,(hs w (hc hw)).2 hz,hdc,hD,hsmall,hn]
  have hcore : Core G C := fun w hw => by linarith only [hdeg w hw,hcu,hn]
  have had : a ∈ D := mem_sdiff.mpr ⟨ha,by simp [C]⟩
  have hxd : x ∈ D := mem_sdiff.mpr ⟨hx,by simp [C]⟩
  have hed : E ⊆ D := sdiff_subset
  have hplan : Plan F (fun _ => 0) E.val 0 := by
    simpa using ((Plan.nil (F:=F) (s:=fun _ => 0)).extra E)
  obtain ⟨v,hv,hv',ev⟩ := fresh (C:=C) (B:=D) (r:=D.card)
    (by linarith only [hacc a ha,hD,hsmall,hn]) t.bound le_rfl e
  obtain ⟨y,hy,hy',ey⟩ := fresh (C:=C) (B:=insert v D) (r:=(D.card:ℝ)+1)
    (by linarith only [hacc x hx,hD,hsmall,hn]) t.bound (cins v D) g
  have hvy : v ≠ y := by rintro rfl;exact hy' (mem_insert_self _ _)
  let W := insert y (insert v D)
  have hdw : D ⊆ W := fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
  have hvw : v ∈ W := by simp [W]
  have hyw : y ∈ W := by simp [W]
  have hw : (W.card:ℝ) ≤ 6*ζ*N := by
    unfold W;linarith only [hD,cins v D,cins y (insert v D),t.spare]
  obtain ⟨S,cap,hS,hf,hsize,he,_,hrun⟩ := t.ready C E W (fun _ => 0) 0 a v x y
    hcl hdeg hcore.cuts (fun _ _ _ _ => by norm_num) (fun w hw => hacc w (sdiff_subset (hed hw)))
    hplan (hed.trans hdw) hw ev.last ey.last hv hy (hdw had) hvw (hdw hxd) hyw
  obtain ⟨R,hr,hR,heq⟩ := remainder hv hy hvy hS (disjoint_right.mp hf hvw)
    (disjoint_right.mp hf hyw) hsize hn
  have hcore' : Core G R := by
    intro w hw
    linarith only [deg_inside (G:=G) hr w,hdeg w (hr hw),hR,hcu,castle hr,hn]
  have hfit := t.dense C R cap hr (by linarith only [hcl,hR,hn]) hcore hcore' he
  have hDval : E.val + ({a}+{x}) = D.val := by
    have hpair : ({a,x}:Finset V) ⊆ D := by simp only [insert_subset_iff,singleton_subset_iff];exact ⟨had,hxd⟩
    have h' := cpartition hpair
    rw [put (by simp [hne] : a ∉ ({x}:Finset V))] at h'
    exact h'
  have hA : D.val+C.val = A.val := cpartition hc
  rw [← hDval,← heq] at hA
  rw [← hA]
  convert (ev.run.cat (hrun _ hfit)).cat ey.rev.run using 1
  ac_rfl

theorem sparse (t : Supply F ζ β) (hd : Dense G (1/2)) (h : Split A B Z ζ)
    (ha : Side G A A Z ζ) (hb : Side G B B Z ζ) : Hamilton F := by
  have hs := mul_le_mul_of_nonneg_right t.small.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  obtain ⟨a,ha',b,hb',x,hx,y,hy,hax,hby,e,g⟩ := crossings hd
    (Nat.cast_lt (α:=ℝ) |>.mp (by rw [Nat.cast_one];linarith [t.big,h.low]))
    (Nat.cast_lt (α:=ℝ) |>.mp (by rw [Nat.cast_one];linarith [t.big,h.high])) h.toParts
  have h1 := sparse_path t h ha ha' hx hax e g
  have h2 := sparse_path t h.flip hb hy hb' hby.symm g.symm e.symm
  have H := h1.cat h2
  rw [← combine h.dis,h.all] at H
  exact H.close
end Sharp.Link