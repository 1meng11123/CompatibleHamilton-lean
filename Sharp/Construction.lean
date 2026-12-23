import Sharp.Owners
import Sharp.Arcs
import Mathlib.Data.Fintype.BigOperators

open Finset Sum
open scoped Classical
noncomputable section
namespace Sharp.Blocks

lemma split_count {X Y : Type} [Fintype X] [Fintype Y] (p : X ⊕ Y → Prop)
    [DecidablePred p] : (univ.filter p).card =
    (univ.filter (fun x => p (inl x))).card + (univ.filter (fun y => p (inr y))).card := by
  simpa only [sum_boole,Nat.cast_id] using
    Fintype.sum_sum_type (fun z => if p z then (1:ℕ) else 0)

abbrev V (a b m : ℕ) := Fin a ⊕ Fin b ⊕ Fin m
variable {a b m r h : ℕ}

def edges (r h : ℕ) : V a b m → V a b m → Prop
  | inl _, inl _ => False
  | inl x, inr (inr z) => link r x z
  | inr (inr z), inl x => link r x z
  | inr (inr x), inr (inr z) => arc h x z ∨ arc h z x
  | inr (inl x), inr (inl y) => x ≠ y
  | _, _ => True

def graph (r : ℕ) (hh : 2*h < m) : Graph (V a b m) where
  Adj := edges r h
  symm := by
    constructor
    rintro (x|y|z) (u|v|w) <;> simp [edges,or_comm,ne_comm]
  loopless := by
    constructor
    rintro (x|y|z) <;> simp [edges]
    exact fun e => arc_asymm hh e e

def own (r h : ℕ) : V a b m → V a b m → Prop
  | inr (inr z), inl x => link r x z
  | inr (inr z), inr (inr w) => arc h z w
  | _, _ => False

def assign (r : ℕ) (hh : 2*h < m) : Assignment (graph (a:=a) (b:=b) r hh) where
  own := own r h
  asymm := by
    rintro (x|y|z) (u|v|w) <;> simp [own]
    exact arc_asymm hh

def capacity : V a b m → ℕ
  | inl _ => 0
  | inr (inl _) => 2
  | inr (inr _) => 1

def charge (r h : ℕ) : V a b m → V a b m → Prop
  | inr (inl _), _ => True
  | x, y => own r h x y

theorem obstruction (hab : a = b+1) (hh : 2*h < m) (r : ℕ) :
    ¬ ∃ H, Factor (graph (a:=a) (b:=b) r hh) H ∧
      Compatible (same (graph r hh) (assign r hh).paint) H := by
  apply (assign r hh).impossible (charge r h) capacity
  · rintro (x|y|z) (u|v|w) <;> simp [graph,edges,charge,own]
  · simp [V,Fintype.sum_sum_type,capacity]
    omega
  · intro H hH hc
    rintro (x|y|z)
    · simp [charge,own,capacity]
    · simp [charge,hH.2,capacity]
    · exact (assign r hh).own_once hH hc _

theorem load (hr : 0 < r) (hrm : r ≤ m) (hh : 2*h < m) (x : V a b m) :
    (univ.filter ((assign r hh).own x)).card ≤ a*r/m+1+h := by
  rcases x with x|y|z
  · simp [assign,own]
  · simp [assign,own]
  · rw [split_count,split_count (X:=Fin b)]
    simp [assign,own,out_count hh]
    exact (columns (a:=a) hr hrm z).2

theorem degrees (hr : 0 < r) (hrm : r < m) (hh : 2*h < m)
    (hfill : r ≤ a*r/m+2*h) (x : V a b m) :
    b+r ≤ (nb (graph r hh) x).card := by
  rw [nb,split_count,split_count (X:=Fin b)]
  rcases x with x|y|z
  · simp [graph,edges,row hrm.le]
  · have hy : (univ.filter (fun v => y ≠ v)).card = b-1 := by
      rw [show univ.filter (fun v => y ≠ v) = univ.erase y by ext; simp [ne_comm]]
      simp
    simp [graph,edges,hy]
    omega
  · simp [graph,edges,arc_count hh]
    have hc := (columns (a:=a) hr hrm.le z).1
    omega

theorem example_of_parameters {d L : ℝ} {n : ℕ} (hn : a + (b+m) = n) (hab : a = b+1)
    (hr : 0 < r) (hrm : r < m) (hh : 2*h < m) (hfill : r ≤ a*r/m+2*h)
    (hd : d*n ≤ ((b+r : ℕ) : ℝ)) (hl : ((a*r/m+1+h : ℕ) : ℝ) ≤ L) : ExampleAt n d L := by
  have hc : Fintype.card (V a b m) = n := by simpa [V] using hn
  refine ⟨V a b m,inferInstance,hc,graph r hh,_,(assign r hh).paint,?_,?_,obstruction hab hh r⟩
  · intro x
    rw [hc]
    exact hd.trans (Nat.cast_le.mpr (degrees hr hrm hh hfill x))
  · intro x i
    exact ((assign r hh).mono (show 1 ≤ a*r/m+1+h from (Nat.le_add_left 1 _).trans (Nat.le_add_right _ _))
      (load hr hrm.le hh) x i).trans hl
end Sharp.Blocks