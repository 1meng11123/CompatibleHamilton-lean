import Sharp.Model
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Combinatorics.Hall.Finite

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V}

abbrev Clone (V : Type) := V × Bool
def allowed (G : Graph V) (M : V → Finset V) (x : Clone V) (y : V) :=
  G.Adj x.1 y ∧ (x.2 = false ∨ y ∉ M x.1)
def J (G : Graph V) (M : V → Finset V) (x y : Clone V) :=
  allowed G M x y.1 ∧ allowed G M y x.1

def Paired (G : Graph V) (M : V → Finset V) :=
  ∃ π : Equiv.Perm (Clone V), ∀ x, J G M x (π x)

def valid (F : System G) (p : Clone V → V) :=
  (∀ x, G.Adj x.1 (p x)) ∧ ∀ v, p (v,false) ≠ p (v,true) ∧
    ¬ F.bad v (p (v,false)) (p (v,true))

/-- Each choice contributes +1 on its directed edge, -1 on the reverse. -/
def unitFlow (v u : V) : V × V → ℝ :=
  fun e => (if e = (v,u) then 1 else 0) - (if e = (u,v) then 1 else 0)

def imbalance (p : Clone V → V) : V × V → ℝ :=
  ∑ x, unitFlow x.1 (p x)

/-- A convex combination is a distribution over simultaneous local choices.
Its one-vertex marginals are the q distributions in eq:trans. -/
def Balanced (F : System G) := (0 : V × V → ℝ) ∈ convexHull ℝ (imbalance '' {p | valid F p})

lemma compatible_choice (F : System G) {b : ℝ} (hb : BoundedAt F b) (w : V → V → ℝ) (hw : ∀ u v, w u v = -w v u)
    (hdeg : ∀ v, (nb G v).Nonempty)
    (hpair : ∀ M : V → Finset V, (∀ v, M v ⊆ nb G v) →
      (∀ v, ((M v).card : ℝ) ≤ b+1) →
      Paired G M) :
    ∃ p, valid F p ∧ ∑ x, w x.1 (p x) ≤ 0 := by
  have hx (v : V) := exists_min_image (nb G v) (w v) (hdeg v)
  choose a ha hmin using hx
  let M := fun v => insert (a v) (univ.filter (F.bad v (a v)))
  have hsub (v : V) : M v ⊆ nb G v := by
    intro y hy
    rcases mem_insert.mp hy with e | bad
    · exact e.symm ▸ ha v
    exact mem_nb.mpr (F.valid (mem_filter.mp bad).2).2.1
  have hc (v : V) : ((M v).card : ℝ) ≤ b+1 := by
    have h := hb v (a v) (mem_nb.mp (ha v))
    have e : a v ∉ univ.filter (F.bad v (a v)) :=
      fun h' => (F.valid (mem_filter.mp h').2).2.2 rfl
    simp only [M,card_insert_of_notMem e,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left h _
  obtain ⟨π,hπ⟩ := hpair M hsub hc
  have hn (v : V) : (nb G v \ M v).Nonempty := by
    exact ⟨(π (v,true)).1,mem_sdiff.mpr ⟨mem_nb.mpr (hπ (v,true)).1.1,
      ((hπ (v,true)).1.2).resolve_left (by simp)⟩⟩
  choose c hc' hmin' using fun v => exists_min_image _ (w v) (hn v)
  let p (x : Clone V) := if x.2 then c x.1 else a x.1

  refine ⟨p,⟨?_,?_⟩,?_⟩
  · rintro ⟨v,_|_⟩
    · exact mem_nb.mp (ha v)
    · exact mem_nb.mp (mem_sdiff.mp (hc' v)).1
  · intro v
    have he := (mem_sdiff.mp (hc' v)).2
    simp only [M,mem_insert,mem_filter,mem_univ,true_and,not_or] at he
    exact ⟨Ne.symm he.1,he.2⟩
  · let cost (x : Clone V) := w x.1 (p x)
    have hcst (x : Clone V) (y : V) (h : allowed G M x y) :
        cost x ≤ w x.1 y := by
      rcases x with ⟨v,_|_⟩
      · exact hmin v y (mem_nb.mpr h.1)
      · exact hmin' v y (mem_sdiff.mpr ⟨mem_nb.mpr h.1,h.2.resolve_left (by simp)⟩)
    have hs : ∑ x, (cost x + cost (π x)) ≤ 0 := by
      apply sum_nonpos
      intro x _
      have h1 := hcst x _ (hπ x).1
      have h2 := hcst (π x) _ (hπ x).2
      rw [hw] at h1
      linarith
    rw [sum_add_distrib,Equiv.sum_comp π cost] at hs
    change ∑ x, cost x ≤ 0
    linarith

theorem balanced_of_pairing (F : System G) {b : ℝ} (hb : BoundedAt F b)
    (hdeg : ∀ v, (nb G v).Nonempty)
    (hpair : ∀ M : V → Finset V, (∀ v, M v ⊆ nb G v) →
      (∀ v, ((M v).card : ℝ) ≤ b+1) → Paired G M) : Balanced F := by
  unfold Balanced
  by_contra h
  have hf : (imbalance '' {p | valid F p}).Finite := Set.toFinite _
  obtain ⟨L,z,hz,hL⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) (hf.isCompact_convexHull ℝ).isClosed h
  rw [map_zero] at hz
  let w (v u : V) := L (unitFlow v u)
  have hw (v u : V) : w v u = - w u v := by
    unfold w
    rw [← map_neg]
    congr 1
    ext e
    simp [unitFlow]
  obtain ⟨p,hp,hle⟩ := compatible_choice F hb w hw hdeg hpair
  have he := hL (imbalance p) (subset_convexHull ℝ _ ⟨p,hp,rfl⟩)
  rw [imbalance,map_sum] at he
  exact (not_lt.mpr hle) (hz.trans he)
end Sharp