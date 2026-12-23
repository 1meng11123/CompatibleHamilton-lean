import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V]

abbrev Graph (V : Type) := SimpleGraph V
def nb (G : Graph V) (x : V) := univ.filter (G.Adj x)
@[simp] theorem mem_nb {G : Graph V} {x y : V} : y ∈ nb G x ↔ G.Adj x y := by
  simp [nb]

def Dense (G : Graph V) (d : ℝ) := ∀ x, d * Fintype.card V ≤ ((nb G x).card : ℝ)

/-- At vertex x the two distinct incident edges are represented by neighbours u and v. -/
structure System (G : Graph V) where
  bad : V → V → V → Prop
  symm : ∀ {x u v}, bad x u v → bad x v u
  valid : ∀ {x u v}, bad x u v → G.Adj x u ∧ G.Adj x v ∧ u ≠ v

variable {G : Graph V}
def BoundedAt (F : System G) (b : ℝ) :=
  ∀ x u, G.Adj x u → ((univ.filter (F.bad x u)).card : ℝ) ≤ b

def Compatible (F : System G) (H : Graph V) :=
  ∀ x u v, H.Adj x u → H.Adj x v → ¬ F.bad x u v

/-- A spanning 2-factor on precisely V. Connectedness makes it a Hamilton cycle. -/
def Factor (G H : Graph V) := H ≤ G ∧ ∀ x, (nb H x).card = 2
def Hamilton (F : System G) := ∃ H, Factor G H ∧ H.Connected ∧ Compatible F H

structure Coloring (V C : Type) where
  col : V → V → C
  symm : ∀ x y, col x y = col y x

variable {C : Type}
def Mono (G : Graph V) (c : Coloring V C) (b : ℝ) :=
  ∀ x i, (((nb G x).filter (fun v => c.col x v = i)).card : ℝ) ≤ b

def same (G : Graph V) (c : Coloring V C) : System G where
  bad x u v := G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ c.col x u = c.col x v
  symm := fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  valid := fun h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem same_bound {c : Coloring V C} {b : ℝ} (h : Mono G c b) :
    BoundedAt (same G c) (b-1) := by
  intro x u hu
  have hi : insert u (univ.filter ((same G c).bad x u)) ⊆
      (nb G x).filter (fun v => c.col x v = c.col x u) := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h'
    · exact mem_filter.mpr ⟨mem_nb.mpr hu,rfl⟩
    have hv' := (mem_filter.mp h').2
    exact mem_filter.mpr ⟨mem_nb.mpr hv'.2.1, hv'.2.2.2.symm⟩
  have he := card_le_card hi
  rw [card_insert_of_notMem (by simp [same])] at he
  have ha : ((univ.filter ((same G c).bad x u)).card : ℝ) + 1 ≤
      (((nb G x).filter (fun v => c.col x v = c.col x u)).card : ℝ) := by exact_mod_cast he
  linarith [h x (c.col x u)]

def Wins (d l : ℝ) :=
  ∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
    ∀ G : Graph W, Dense G d → ∀ F : System G,
      BoundedAt F (l * Fintype.card W) → Hamilton F

def WinsPC (d l : ℝ) :=
  ∃ N : ℕ, ∀ (W : Type) [Fintype W], N ≤ Fintype.card W →
    ∀ G : Graph W, Dense G d → ∀ (D : Type) (c : Coloring W D),
      Mono G c (l * Fintype.card W) → Hamilton (same G c)

def region (P : ℝ → Prop) : Set ℝ := {c | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → P l}
def mu (d : ℝ) := sSup (region (Wins d))
def muPC (d : ℝ) := sSup (region (WinsPC d))

theorem transfer {d l : ℝ} (h : Wins d l) : WinsPC d l := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N, ?_⟩
  intro W inst hn G hG D c hc
  apply hN W hn G hG
  intro x y hy
  exact (same_bound hc x y hy).trans (sub_le_self _ zero_le_one)

theorem zero_region (P : ℝ → Prop) : 0 ∈ region P :=
  ⟨le_rfl,fun _ h h' => False.elim (not_lt.mpr h h')⟩

/-- A single constant for all sufficiently large orders. -/
def ExampleAt (n : ℕ) (d b : ℝ) :=
  ∃ (W : Type) (_ : Fintype W), Fintype.card W = n ∧
    ∃ (G : Graph W) (D : Type) (c : Coloring W D), Dense G d ∧ Mono G c b ∧
      ¬ ∃ H, Factor G H ∧ Compatible (same G c) H

def Obstructions (d a : ℝ) := ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ExampleAt n d (a*n + K)

end Sharp