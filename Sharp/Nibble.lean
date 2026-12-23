import Sharp.Density
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} {G : Graph V} {F : System G}

def degH (H : Finset (Finset V)) (v : V) := (H.filter (v ∈ ·)).card
def codegH (H : Finset (Finset V)) (v w : V) :=
  (H.filter (fun T => v ∈ T ∧ w ∈ T)).card

structure AlmostRegular (S : Finset V) (H : Finset (Finset V)) (k D : ℕ) (γ : ℝ) : Prop where
  unif : ∀ T ∈ H, T ⊆ S ∧ T.card = k
  maxDeg : ∀ v ∈ S, (degH H v : ℝ) ≤ (1+γ)*D
  fewLow : ((S.filter (fun v => (degH H v:ℝ) < (1-γ)*D)).card:ℝ) ≤ γ*S.card
  codeg : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → (codegH H v w:ℝ) ≤ γ*D

/-- External theorem thm:nibble as stated at main.tex 475–478, in ε-γ form.
The scale D is an integer here. This is the only version needed in the proof. -/
axiom PSou_2_2 (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
  ∃ γ : ℝ, 0 < γ ∧ ∃ L : ℕ, ∀ (V : Type) (S : Finset V) (H : Finset (Finset V))
    (D : ℕ), L ≤ D → D ≤ S.card → AlmostRegular S H k D γ →
    ∃ P ⊆ H, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ((S \ P.biUnion id).card:ℝ) ≤ ε*S.card

theorem complete_singletons {β : ℝ} {S : Finset V} {k : ℕ} (hb : 0 < β)
    (hk : 2/β < (k:ℝ)) {P : Finset (Finset V)}
    (hu : ∀ T ∈ P, T ⊆ S ∧ T.card = k) (hp : ∀ T ∈ P, PathOn F T)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id)
    (hs : ((S \ P.biUnion id).card:ℝ) ≤ β/2*S.card) : Cover F S (β*S.card) := by
  have ht : P.biUnion id ⊆ S := by
    intro v hv
    obtain ⟨T,hT,hv'⟩ := mem_biUnion.mp hv
    exact (hu T hT).1 hv'
  have he : P.card*k ≤ S.card := by
    have h := card_le_card ht
    rw [card_biUnion hd,sum_congr rfl (show ∀ T ∈ P, (id T).card = k from
      fun T hT => (hu T hT).2),sum_const,smul_eq_mul] at h
    exact h
  have hh : (P.card:ℝ)*k ≤ S.card := by exact_mod_cast he
  refine ⟨P,fun T hT => ⟨(hu T hT).1,hp T hT⟩,hd,?_⟩
  rw [div_lt_iff₀ hb] at hk
  linarith [mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α:=ℝ) P.card),
    mul_le_mul_of_nonneg_left hh hb.le]

theorem nibble_cover {β : ℝ} {k : ℕ} (hb : 0 < β) (hk : 2/β < (k:ℝ)) (hk' : 2 ≤ k) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ L : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G)
    (S : Finset V) (H : Finset (Finset V)) (D : ℕ), L ≤ D → D ≤ S.card →
    AlmostRegular S H k D γ → (∀ T ∈ H, PathOn F T) → Cover F S (β*S.card) := by
  obtain ⟨γ,hγ,L,hL⟩ := PSou_2_2 k hk' (β/2) (by positivity)
  refine ⟨γ,hγ,L,?_⟩
  intro W inst G F S H D hD hD' hreg hpath
  obtain ⟨P,hP,hd,hs⟩ := hL W S H D hD hD' hreg
  exact complete_singletons hb hk (fun T h => hreg.unif T (hP h))
    (fun T h => hpath T (hP h)) hd hs
end Sharp