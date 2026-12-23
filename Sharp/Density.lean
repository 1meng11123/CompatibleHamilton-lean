import Sharp.Model
import Sharp.Opt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.LeftRight

open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {d l η ξ : ℝ}

def ordered (G : Graph V) (X Y : Finset V) : ℝ :=
  ∑ v ∈ X, (((nb G v ∩ Y).card):ℝ)

def Large (G : Graph V) (η ξ : ℝ) :=
  ∀ X Y : Finset V, (1/2-η)*Fintype.card V ≤ X.card →
    (1/2-η)*Fintype.card V ≤ Y.card → ξ*(Fintype.card V:ℝ)^2 ≤ ordered G X Y

def DenseOn (G : Graph V) (S : Finset V) (d : ℝ) :=
  ∀ v ∈ S, d*S.card ≤ ((nb G v ∩ S).card:ℝ)

/-- Ordered vertices of a nonempty compatible path, including order one. -/
def PathOn (F : System G) (T : Finset V) :=
  T.Nonempty ∧ ∃ p : Fin T.card → V, Function.Injective p ∧ univ.image p = T ∧
    (∀ i j, i.val+1 = j.val → G.Adj (p i) (p j)) ∧
    (∀ i j k, i.val+1 = j.val → j.val+1 = k.val → ¬ F.bad (p j) (p i) (p k))

/-- A compatible linear forest represented by its disjoint paths. Every vertex
of S outside their union is an implicit singleton component and counts once. -/
def Cover (F : System G) (S : Finset V) (c : ℝ) :=
  ∃ P : Finset (Finset V), (∀ T ∈ P, T ⊆ S ∧ PathOn F T) ∧
    (P : Set (Finset V)).PairwiseDisjoint id ∧
    ((P.card:ℝ) + (S \ P.biUnion id).card ≤ c)

lemma degree_inter (hd : Dense G d) (v : V) (S : Finset V) :
    d*Fintype.card V + S.card - Fintype.card V ≤ ((nb G v ∩ S).card:ℝ) := by
  have hh := card_union_add_card_inter (nb G v) S
  have hu := card_le_univ (nb G v ∪ S)
  have h : ((nb G v).card:ℝ)+S.card ≤ Fintype.card V + ((nb G v ∩ S).card:ℝ) := by
    exact_mod_cast (show (nb G v).card+S.card ≤ Fintype.card V+(nb G v ∩ S).card by omega)
  linarith [hd v]

lemma ordered_lower (hd : Dense G d) (X Y : Finset V) :
    X.card * (d*Fintype.card V + Y.card - Fintype.card V) ≤ ordered G X Y := by
  simpa only [ordered,sum_const,nsmul_eq_mul] using sum_le_sum (s:=X) (fun v _ => degree_inter hd v Y)

theorem always_large (hd : Dense G d) (_hη : η < 1/12) (hη' : η < d-1/2) :
    Large G η ((1/2-η)*(d-1/2-η)) := by
  intro X Y hx hy
  have hn := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have hy' : (d-1/2-η)*Fintype.card V ≤ d*Fintype.card V+Y.card-Fintype.card V := by linarith
  apply le_trans _ (ordered_lower hd X Y)
  have h := mul_le_mul hx hy' (mul_nonneg (by linarith) hn) (Nat.cast_nonneg _)
  linarith only [h]

lemma residual_density {α d' : ℝ} {S : Finset V} (hd : Dense G d)
    (hs : (1-α)*Fintype.card V ≤ S.card) (hd' : 0 ≤ d') (ha : d' ≤ d-α) :
    DenseOn G S d' := by
  intro v _
  have hle : (S.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ S
  apply le_trans _ (degree_inter hd v S)
  linarith [mul_le_mul_of_nonneg_left hle hd',mul_le_mul_of_nonneg_right ha
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

lemma residual_bound {α l' : ℝ} {S : Finset V} (hb : BoundedAt F (l*Fintype.card V))
    (hs : (1-α)*Fintype.card V ≤ S.card) (hl : 0 ≤ l') (ha : l ≤ l'*(1-α)) :
    BoundedAt F (l'*S.card) := by
  intro x u h
  apply (hb x u h).trans
  linarith [mul_le_mul_of_nonneg_left hs hl,mul_le_mul_of_nonneg_right ha
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

lemma strict_slack (hd : 1/2 < d) (hl : l < f d) :
    ∃ d' l' : ℝ, 1/2 < d' ∧ d' < d ∧ l < l' ∧ l' < f d' := by
  have h : ∀ᶠ x in 𝓝[<] d, 1/2 < x ∧ l < f x := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    exact (lt_mem_nhds hd).and (continuous_f.continuousAt.eventually (lt_mem_nhds hl))
  obtain ⟨x,⟨hx',hl'⟩,hx⟩ := (h.and (show ∀ᶠ x in 𝓝[<] d, x < d from self_mem_nhdsWithin)).exists
  obtain ⟨y,hy,hy'⟩ := exists_between hl'
  exact ⟨x,y,hx',hx,hy,hy'⟩
end Sharp