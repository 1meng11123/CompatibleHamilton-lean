import Sharp
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

open Sharp Finset SimpleGraph
open scoped Classical
noncomputable section
namespace Review
variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma nb_card (H : SimpleGraph V) (x : V) :
    (nb H x).card = (H.neighborSet x).ncard := by
  have e : (↑(nb H x) : Set V) = H.neighborSet x := by ext; simp
  rw [← e, Set.ncard_coe_finset]

theorem cycle_iff (F : System G) : Hamilton F ↔
    ∃ H : SimpleGraph V, H ≤ G ∧ Compatible F H ∧
    ∃ v : V, ∃ p : H.Walk v v, p.IsHamiltonianCycle := by
  constructor
  · rintro ⟨H, ⟨h, hdeg⟩, hc, hF⟩
    obtain ⟨v⟩ := hc.nonempty
    have hd (x : V) : (H.neighborSet x).ncard = 2 := (nb_card H x).symm.trans (hdeg x)
    have cyc : H.IsCycles := fun x _ => hd x
    obtain ⟨p,hp,he⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := H.connectedComponentMk v) (v := v) (by simp)
      (Set.nonempty_of_ncard_ne_zero (by rw [hd]; decide))
    refine ⟨H,h,hF,v,p,hp,hp.isPath_tail.isHamiltonian_of_mem ?_⟩
    intro x
    have hx : x ∈ p.support := by
      rw [← Walk.mem_verts_toSubgraph, he, ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hc.preconnected _ _)
    rw [← p.cons_tail_support, List.mem_cons] at hx
    rcases hx with rfl | h'
    · exact p.tail.end_mem_support
    · rwa [Walk.support_tail_of_not_nil _ hp.not_nil]
  · rintro ⟨H,h,hF,v,p,hp⟩
    let S := p.toSubgraph
    have hall (x : V) : x ∈ S.verts := by
      rw [Walk.mem_verts_toSubgraph]; exact hp.mem_support x
    have hs := S.spanningCoe_le
    refine ⟨S.spanningCoe, ⟨le_trans hs h, ?_⟩, ?_, fun x u w a b => hF x u w (hs a) (hs b)⟩
    · intro x
      rw [nb_card]
      exact hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support x)
    · letI : Nonempty V := ⟨v⟩
      refine ⟨?_⟩
      intro x y
      let f : S.coe →g S.spanningCoe := ⟨Subtype.val, fun a => a⟩
      exact (p.toSubgraph_connected.coe.preconnected ⟨x,hall x⟩ ⟨y,hall y⟩).map f
#print axioms cycle_iff

lemma exact_iff (n D b : ℕ) : ExactStar n D b ↔
    IsGreatest {i | Guarantee n D i} b := by
  constructor
  · rintro ⟨hb,hs⟩
    refine ⟨hb, ?_⟩
    intro i hi
    change Guarantee n D i at hi
    by_contra! h
    apply hs
    intro V inst hn G hd F hF
    exact hi V hn G hd F fun x u hu =>
      (hF x u hu).trans (Nat.cast_le.mpr (show b+1 ≤ i from h))
  · rintro ⟨hb,hm⟩
    exact ⟨hb, fun h => (Nat.not_succ_le_self b) (hm (a := b+1) h)⟩

#print axioms exact_iff

/-- At x, incident edges are identified with their other ends. Only genuine
distinct pairs in the neighbourhood are read from the unordered family P. -/
def sys (G : SimpleGraph V) (P : V → Set (Sym2 V)) : System G where
  bad x u v := G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ s(u,v) ∈ P x
  valid := fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  symm := by
    rintro x u v ⟨a,b,c,e⟩
    exact ⟨b,a,c.symm,by rwa [Sym2.eq_swap]⟩

omit [Fintype V] in
theorem all_sys (F : System G) : ∃ P, sys G P = F := by
  let t (x : V) : Sym2 V → Prop := Sym2.lift ⟨F.bad x,fun u v =>
    propext ⟨fun h => F.symm h,fun h => F.symm h⟩⟩
  let P : V → Set (Sym2 V) := fun x => {e | t x e}
  have he : (sys G P).bad = F.bad := by
    funext x u v
    apply propext
    exact ⟨fun h => h.2.2.2,fun h => ⟨(F.valid h).1,(F.valid h).2.1,(F.valid h).2.2,h⟩⟩
  have inj (A B : System G) (e : A.bad = B.bad) : A = B := by
    cases A; cases B; cases e; rfl
  exact ⟨P,inj _ _ he⟩

def PaperWins (d l : ℝ) := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ (W : Type) [Fintype W], Fintype.card W = n →
  ∀ G : SimpleGraph W, (∀ x, d*n ≤ ((G.neighborSet x).ncard : ℝ)) →
  ∀ P : W → Set (Sym2 W),
  (∀ x u, G.Adj x u → ((univ.filter (fun v => G.Adj x v ∧ u ≠ v ∧
    s(u,v) ∈ P x)).card : ℝ) ≤ l*n) →
  ∃ H : SimpleGraph W, H ≤ G ∧
    (∀ x u v, H.Adj x u → H.Adj x v → u ≠ v → s(u,v) ∉ P x) ∧
    ∃ v : W, ∃ p : H.Walk v v, p.IsHamiltonianCycle

theorem wins_iff (d l : ℝ) : Wins d l ↔ PaperWins d l := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    rintro n hn W inst rfl G hd P hb
    have hb' : BoundedAt (sys G P) (l * Fintype.card W) := by
      intro x u hu
      simpa [sys,hu] using hb x u hu
    obtain ⟨H,hh,hf,hp⟩ := (cycle_iff _).mp
      (h W hn G (by simpa [Sharp.Dense, nb_card] using hd) _ hb')
    exact ⟨H,hh,fun x u v a b c e => hf x u v a b ⟨hh a,hh b,c,e⟩,hp⟩
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro W inst hn G hd F hb
    obtain ⟨P,rfl⟩ := all_sys F
    have hb' := h _ hn W rfl G (by simpa [Sharp.Dense,nb_card] using hd) P
    have hb'' : ∀ x u, G.Adj x u → ((univ.filter (fun v => G.Adj x v ∧ u ≠ v ∧
        s(u,v) ∈ P x)).card : ℝ) ≤ l * Fintype.card W := by
      intro x u hu
      simpa [sys,hu] using hb x u hu
    obtain ⟨H,hh,hf,hp⟩ := hb' hb''
    exact (cycle_iff _).mpr ⟨H,hh,fun x u v a b e =>
      hf x u v a b e.2.2.1 e.2.2.2,hp⟩
#print axioms wins_iff

def PaperPC (d l : ℝ) := ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ (W : Type) [Fintype W], Fintype.card W = n →
  ∀ G : SimpleGraph W, (∀ x, d*n ≤ ((G.neighborSet x).ncard : ℝ)) →
  ∀ (D : Type) (c : Sym2 W → D),
  (∀ x i, ((univ.filter (fun v => G.Adj x v ∧ c s(x,v) = i)).card : ℝ) ≤ l*n) →
  ∃ H : SimpleGraph W, H ≤ G ∧
    (∀ x u v, H.Adj x u → H.Adj x v → u ≠ v → c s(x,u) ≠ c s(x,v)) ∧
    ∃ v : W, ∃ p : H.Walk v v, p.IsHamiltonianCycle

omit [Fintype V] in
lemma extend_colors {D : Type} (c : G.edgeSet → D) :
    ∃ t : Sym2 V → Option D, ∀ e : G.edgeSet, t e = some (c e) := by
  exact ⟨fun e => if h : e ∈ G.edgeSet then some (c ⟨e,h⟩) else none,
    fun e => by simp [e.property]⟩

theorem pc_iff (d l : ℝ) : WinsPC d l ↔ PaperPC d l := by
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    rintro n hn W inst rfl G hd D c hb
    let t : Coloring W D := ⟨fun x y => c s(x,y),fun _ _ => congrArg c Sym2.eq_swap⟩
    have hb' : Mono G t (l * Fintype.card W) := by
      simpa [Mono,t,nb,filter_filter] using hb
    obtain ⟨H,hh,hf,hp⟩ := (cycle_iff _).mp
      (h W hn G (by simpa [Sharp.Dense,nb_card] using hd) D t hb')
    exact ⟨H,hh,fun x u v a b g e => hf x u v a b ⟨hh a,hh b,g,e⟩,hp⟩
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    intro W inst hn G hd D c hb
    let t : Sym2 W → D := Sym2.lift ⟨c.col,c.symm⟩
    have hb' : ∀ x i, ((univ.filter (fun v => G.Adj x v ∧ t s(x,v) = i)).card : ℝ)
        ≤ l * Fintype.card W := by
      simpa [Mono,t,nb,filter_filter] using hb
    obtain ⟨H,hh,hf,hp⟩ := h _ hn W rfl G (by simpa [Sharp.Dense,nb_card] using hd) D t hb'
    exact (cycle_iff _).mpr ⟨H,hh,fun x u v a b e =>
      hf x u v a b e.2.2.1 e.2.2.2,hp⟩

theorem paper_formula {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    let y := if d ≤ 5/9 then d-1/3 else (d+√(2*d-1))/4
    sSup {c : ℝ | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → PaperWins d l} = y ∧
    sSup {c : ℝ | 0 ≤ c ∧ ∀ l, 0 ≤ l → l < c → PaperPC d l} = y := by
  simp only [← wins_iff, ← pc_iff]
  exact ⟨(Sharp.full hd hu).1,(Sharp.full hd hu).2.1⟩
#print axioms extend_colors
#print axioms pc_iff
#print axioms paper_formula

theorem paper_obstruction {d : ℝ} (hd : 1/2 ≤ d) (hu : d < 1) :
    let y := if d ≤ 5/9 then d-1/3 else (d+√(2*d-1))/4
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (W : Type) (_ : Fintype W), Fintype.card W = n ∧
      ∃ (G : SimpleGraph W) (D : Type) (c : Sym2 W → D),
        (∀ x, d*n ≤ ((G.neighborSet x).ncard : ℝ)) ∧
        (∀ x i, ((univ.filter (fun v => G.Adj x v ∧ c s(x,v) = i)).card : ℝ) ≤ y*n+24) ∧
        ¬ ∃ H : SimpleGraph W, H ≤ G ∧ (∀ x, (H.neighborSet x).ncard = 2) ∧
          ∀ x u v, H.Adj x u → H.Adj x v → u ≠ v → c s(x,u) ≠ c s(x,v) := by
  obtain ⟨N,h⟩ := Sharp.weighted_all hd hu
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨W,inst,he,G,D,c,hg,hc,hno⟩ := (h n hn).integral
  subst n
  let t : Sym2 W → D := Sym2.lift ⟨c.col,c.symm⟩
  refine ⟨W,inst,rfl,G,D,t,?_,?_,?_⟩
  · simpa [Sharp.Dense,nb_card] using hg
  · simpa [Mono,t,nb,filter_filter,Sharp.f] using hc
  · rintro ⟨H,hh,h2,hp⟩
    apply hno
    exact ⟨H,⟨hh,fun x => (nb_card H x).trans (h2 x)⟩,
      fun x u v a b e => hp x u v a b e.2.2.1 e.2.2.2⟩

theorem paper_finite {n D k ℓ : ℕ} (hn : 12 ≤ n) (hn' : n = 3*k+ℓ)
    (hℓ : 1 ≤ ℓ) (hℓ' : ℓ ≤ 3) (hd : n ≤ 2*D) (hu : 9*D ≤ 5*n) :
    let r := D-k
    2 ≤ r ∧ IsGreatest {i | Guarantee n D i}
      (if ℓ = 1 ∧ r % 2 = 1 then r-1 else r-2) := by
  exact ⟨by omega,(exact_iff _ _ _).mp (finite_formula hn hn' hℓ hℓ' hd hu)⟩

#print axioms paper_obstruction
#print axioms paper_finite
end Review
