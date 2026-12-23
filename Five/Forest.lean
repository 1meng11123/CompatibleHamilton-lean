import Five.Segments
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Paper
open Link
variable {V : Type} {G H : Graph V} {J : System H} {C : Finset V}
  {s : V → ℤ} {ρ b β : ℝ} {M : Multiset V} {k : ℕ}
local notation "n" => (C.card:ℝ)

/-- H is represented on the ambient vertex type with active vertex set C.
All pairs outside C are nonedges. -/
structure Host (H G : Graph V) (C : Finset V) : Prop where
  le : H ≤ G
  inside : ∀ ⦃x y⦄, H.Adj x y → x ∈ C

/-- A sign encodes the two bipartition classes. A score of zero
on a multiset therefore says the two part sizes are equal. -/
def Regime (H : Graph V) (C : Finset V) (ρ : ℝ) : Option (V → ℤ) → Prop
  | none => Rich H C ρ
  | some s => (∀ x : V, s x = 1 ∨ s x = -1) ∧ Alt H C s ∧
      ∀ x ∈ C, 12*(C.card:ℝ)/25 ≤ deg H.Adj C x

def Balanced : Option (V → ℤ) → Multiset V → Prop
  | none, _ => True
  | some s, M => score s M = 0

def Ready (J : System H) (C : Finset V) (ρ β : ℝ) (M : Multiset V) :=
  ∀ cap, Enough J C ρ (β*C.card) cap → Fits (Load J C ρ) cap 0 M

lemma ready_zero : Ready J C ρ β 0 := fun _ _ => .nil _

lemma lower_load {a : ℝ} {r : Ticket V} (hle : a ≤ ρ) (h : Load J C ρ r M) :
    Load J C a r M := by
  obtain ⟨⟨hx,hi,hj,hy,h1,h2,h3⟩,hp⟩ := h
  exact ⟨⟨hx,hi,hj,hy,h1,h2,fun x h c g ne e f =>
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h3 x h c g ne e f)⟩,hp⟩

lemma weaken {a : ℝ} {cap : Ticket V → ℕ} {i : ℕ} (hle : a ≤ ρ)
    (h : Fits (Load J C ρ) cap i M) : Fits (Load J C a) cap i M := by
  induction h with
  | nil => exact .nil _
  | cons h hk _ ih => exact .cons (lower_load hle h) hk ih

lemma ready_of_packed {a : ℝ} (hle : a ≤ ρ) (h : Packed J C ρ k M) (hk : (k:ℝ) ≤ β*n) :
    Ready J C a β M := by
  intro cap he
  apply weaken hle
  apply h.fit _ hk
  intro r hr
  apply he
  obtain ⟨hx,hi,hj,hy,h1,h2,h3⟩ := hr
  exact ⟨hx,hi,hj,hy,h1,h2,fun x h c g ne e f =>
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h3 x h c g ne e f)⟩

lemma twin_of_bip (h : Regime H C ρ (some s)) (hn : 100 ≤ n) : Twin H C s := by
  obtain ⟨signs,alt,hd⟩ := h
  refine ⟨alt,signs,?_,fun x hx => by linarith [hd x hx]⟩
  intro x hx
  let T := C.filter fun z => s x + s z = 0
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (C.filter (H.Adj x)).card from
    Nat.cast_pos (α:=ℝ) |>.mp (show 0 < deg H.Adj C x by linarith [hd x hx]))
  obtain ⟨hy,e⟩ := mem_filter.mp hy
  have ht : C.filter (H.Adj y) ⊆ C \ T := by
    intro z hz
    obtain ⟨hz,g⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hz,fun h => ?_⟩
    have a := alt x hx y e
    have b := alt y hy z g
    have c : s x + s z = 0 := (mem_filter.mp h).2
    rcases signs x with h|h <;> omega
  have hi : deg H.Adj C y ≤ ((C \ T).card:ℝ) := castle ht
  rw [csub (show T ⊆ C from filter_subset _ _)] at hi
  change (T.card:ℝ) ≤ _
  linarith [hd y hy]

variable [Fintype V]
theorem forest_ready {mode : Option (V → ℤ)} (hh : Regime H C ρ mode)
    (hn : 100 ≤ n) (hb : BoundedAt J b) (hd : ∀ x ∈ C, 2*b ≤ deg H.Adj C x)
    (hf : Forest J C k M) (hbal : Balanced mode M) (hk : (k:ℝ) ≤ β/2*n) (_hβ : 0 < β) :
    Ready J C (min ρ (1/100)) β M := by
  cases mode with
  | none =>
    exact ready_of_packed (min_le_left _ _) (pack hh hf)
      (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  | some s =>
    have ht := twin_of_bip hh hn
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp (show 0 < n by linarith))
    have hsub : C.filter (H.Adj x) ⊆ C.filter (fun z => s x + s z = 0) := by
      intro z hz
      obtain ⟨hz,e⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,ht.alt x hx z e⟩
    have hle : deg H.Adj C x ≤ 52/100*n := (castle hsub).trans (ht.side x hx)
    have hb' : BoundedAt J (26/100*n) := fun u v e =>
      (hb u v e).trans (by linarith [hd x hx])
    apply ready_of_packed (min_le_right _ _) (balancedPack ht hb' hn hf hbal)
    rw [Nat.cast_mul,Nat.cast_ofNat];linarith
end Sharp.Paper
