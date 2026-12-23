import Sharp.Prescribe
import Sharp.CoreCuts
import Sharp.LiftCover
import Sharp.Packing
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} [Fintype V] {G : Graph V} {F : System G} {C E B : Finset V}
    {ζ β : ℝ}
local notation "N" => (Fintype.card V : ℝ)

def Ready (F : System G) (ζ β : ℝ) :=
  ∀ (C E B : Finset V) (s : V → ℤ) (k : ℤ) (u v x y : V),
    49/100*N ≤ C.card → (∀ z ∈ C, 49/100*N ≤ deg G.Adj C z) →
    Cuts G C (1/40000) → Alt G C s → Access G C E (19/100*N) →
    Plan F s E.val k → E ⊆ B → (B.card:ℝ) ≤ 6*ζ*N →
    G.Adj u v → G.Adj x y → v ∈ C → y ∈ C →
    u ∈ B → v ∈ B → x ∈ B → y ∈ B →
    ∃ (S : Finset V) (cap : Ticket V → ℕ), S ⊆ C ∧ Disjoint S B ∧
      (S.card:ℝ) ≤ N/400 ∧ Enough F C (1/100) (β*C.card) cap ∧
      2*score s ({v}+{y}+E.val+S.val) + s x - s v = k ∧
      ∀ U, Fits (Load F C (1/100)) cap 0 U → Run F u v y x ({v}+{y}+E.val+S.val+U)

structure Supply (F : System G) (ζ β : ℝ) : Prop where
  small : ζ < 1/100000
  big : 1000 ≤ N
  spare : 10 ≤ ζ*N
  bound : BoundedAt F (N/6)
  ready : Ready F ζ β
  dense : ∀ (C S : Finset V) (cap : Ticket V → ℕ), S ⊆ C →
    48/100*N ≤ S.card → Core G C → Core G S → Enough F C (1/100) (β*C.card) cap →
    Fits (Load F C (1/100)) cap 0 S.val
  twin : ∀ (C S : Finset V) (s : V → ℤ) (cap : Ticket V → ℕ), S ⊆ C →
    9/10*N ≤ S.card → Twin G C s → score s S.val = 0 →
    (∀ z ∈ S, 19/40*(S.card:ℝ) ≤ deg G.Adj S z) →
    Enough F C (1/100) (β*C.card) cap → Fits (Load F C (1/100)) cap 0 S.val

lemma bound_up {b d : ℝ} (hb : BoundedAt F b) (h : b ≤ d) : BoundedAt F d :=
  fun _ _ e => (hb _ _ e).trans h

lemma chooseSmall {w : ℝ} (hw : 0 < w) (L : ℕ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1/100000 ∧ 6*ζ*(L+3:ℝ) ≤ w*49/100 := by
  obtain ⟨ζ,hz,he⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/100000)
    (show 0 < (w*49/100)/(6*((L:ℝ)+3)) by positivity))
  rw [lt_min_iff,lt_div_iff₀ (by positivity : (0:ℝ) < 6*((L:ℝ)+3))] at he
  exact ⟨ζ,hz,he.1,by linarith [he.2]⟩

set_option maxHeartbeats 700000 in
theorem supplies : ∃ ζ β : ℝ, 0 < ζ ∧ ζ < 1/100000 ∧ ∃ n : ℕ, ∀ (W : Type) [Fintype W],
    n ≤ Fintype.card W → ∀ (G : Graph W) (F : System G),
    BoundedAt F (Fintype.card W/6:ℝ) → Supply F ζ β := by
  obtain ⟨χ,β,hχ,hβ,K,hK⟩ := absorb (by norm_num : (0:ℝ) < 1/40000)
    (by norm_num : (0:ℝ) < 1/100) (by norm_num : (0:ℝ) < 1/1000)
  obtain ⟨ω,hω,L,M,hM⟩ := join (by norm_num : (0:ℝ) < 1/40000)
  let w := min (1/1000) (min χ ω)
  have hw : 0 < w := lt_min (by norm_num) (lt_min hχ hω)
  obtain ⟨ζ,hz,hz',hζ⟩ := chooseSmall hw L
  obtain ⟨R,hR⟩ := strict_covers (9/10) (3/8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [f]; have he : (4:ℝ)/5 ≤ Real.sqrt (4/5) :=
        (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
        ; rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 4)] at he; linarith) β hβ
  obtain ⟨T,hT⟩ := twin_cover hβ
  obtain ⟨P,hP⟩ := exists_nat_gt (10/ζ)
  rw [div_lt_iff₀ hz] at hP
  refine ⟨ζ,β,hz,hz',1000+P+4*(K+M+R+T),?_⟩
  intro W inst hn H J hb
  let t : ℝ := Fintype.card W
  have ht : 1000+(P:ℝ)+4*(K+M+R+(T:ℝ)) ≤ t := by unfold t;exact_mod_cast hn
  have hn' : 1000 ≤ t := by unfold t;exact_mod_cast (show 1000 ≤ Fintype.card W by omega)
  have ht0 : 0 ≤ t := by linarith
  have hp : (P:ℝ) ≤ t := by unfold t;exact_mod_cast (show P ≤ Fintype.card W by omega)
  have hn1 : (K:ℝ)+M+R+T ≤ t/4 := by linarith [Nat.cast_nonneg (α:=ℝ) P]
  have h0 : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have h1 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (R:ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  refine ⟨hz',hn',by change 10 ≤ ζ*t;linarith [mul_le_mul_of_nonneg_left hp hz.le],hb,?_,?_,?_⟩
  · intro C E B s k u v x y hc hd cut hs he plan hEB hB e g hv hy hu hv' hx hy'
    change 49/100*t ≤ C.card at hc
    change (B.card:ℝ) ≤ 6*ζ*t at hB
    have hnC := cfull C
    change (C.card:ℝ) ≤ t at hnC
    have hdeg : ∀ z ∈ C, 2*(t/6)+C.card/10 ≤ deg H.Adj C z := by
      intro z hz
      apply le_trans _ (hd z hz)
      change _ ≤ 49/100*t
      linarith
    have hcon : Connect J C (ω*C.card) L :=
      hM W H J C (t/6) (Nat.cast_le (α:=ℝ) |>.mp (by linarith)) (by positivity) hb hdeg cut
    let r := w*C.card
    have hr1 : r ≤ χ*C.card := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg _)
    have hr2 : r ≤ ω*C.card := mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg _)
    have hr3 : r ≤ t/1000 := by
      unfold r;linarith only [mul_le_mul (show w ≤ 1/1000 from min_le_left _ _)
        hnC (Nat.cast_nonneg _) (by norm_num)]
    have hcon' : Connect J C r L := by
      intro u v x y e g hv hy B hu hv' hx hy' hB
      exact hcon e g hv hy B hu hv' hx hy' (hB.trans hr2)
    have ha := hK W H J C (t/6) (Nat.cast_le (α:=ℝ) |>.mp (by linarith))
      (by positivity) hb hdeg cut
    have hcost : (B.card:ℝ) + E.card*((L:ℝ)+2) ≤ r := by
      unfold r
      linarith only [hB,mul_le_mul_of_nonneg_right ((castle hEB).trans hB)
        (by positivity : 0 ≤ (L:ℝ)+2),mul_le_mul_of_nonneg_right hζ ht0,
        mul_le_mul_of_nonneg_left hc hw.le]
    have he' : Access H C E (t/6+r+3) := by
      intro z hz
      apply le_trans _ (he z hz)
      change _ ≤ 19/100*t
      linarith
    obtain ⟨S,cap,hS,hf,hsize,hh,hscore,hr⟩ := prescribe plan
      (fun _ hz => mem_val.mp hz) he' hs hb (by positivity) hcon' ha hr1 e g hv hy hu hv' hx hy'
      hEB hcost
    refine ⟨S,cap,hS,hf,?_,hh,hscore,hr⟩
    change (S.card:ℝ) ≤ t/400
    change (S.card:ℝ) ≤ 1/1000*C.card+E.card*((L:ℝ)+2) at hsize
    linarith [Nat.cast_nonneg (α:=ℝ) B.card]
  · intro C S cap hs hc hC hS he
    change 48/100*t ≤ S.card at hc
    apply fit_cover hC.rich he hs
    have hd : DenseOn H S (9/10) := by
      intro x hx
      rw [show nb H x ∩ S = S.filter (H.Adj x) by ext;simp [and_comm]]
      exact hS _ hx
    have hbound : BoundedAt J (3/8*S.card) :=
      bound_up hb (by change t/6 ≤ _;linarith)
    obtain ⟨Q,hq,hf,hc'⟩ := hR W H J S (Nat.cast_le (α:=ℝ) |>.mp (by linarith)) hd hbound
    exact ⟨Q,hq,hf,hc'.trans (mul_le_mul_of_nonneg_left (castle hs) hβ.le)⟩
  · intro C S s cap hs hc htwin he hd hcap
    change 9/10*t ≤ S.card at hc
    apply hT W H J C S s cap _ hs htwin _ he hd _ hcap
    · exact Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_mul,Nat.cast_ofNat];linarith)
    · linarith [castle hs]
    · exact bound_up hb (by change t/6 ≤ _;linarith)
end Sharp.Link