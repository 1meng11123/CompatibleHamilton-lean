import Sharp.PairUp
import Sharp.Balanced
open Finset
open scoped Classical
noncomputable section
namespace Sharp.Link
variable {V : Type} {G : Graph V} {F : System G} {C S : Finset V}
    {s : V → ℤ} {n : ℕ}

lemma lift_line {x y : S} {M : Multiset S} (hs : S ⊆ C)
    (h : Line (restrictF F S) univ x y M) :
    Line F C x.val y.val (M.map Subtype.val) := by
  induction h with
  | @edge x y _ _ e =>
    rw [Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton]
    exact .edge (hs x.property) (hs y.property) e
  | @next x i j T _ e _ ih =>
    rw [Multiset.map_add,Multiset.map_singleton]
    exact .next (hs x.property) ⟨e.first,e.last,fun h => e.ne (Subtype.ext h),e.ok⟩ ih

lemma lift_forest {M : Multiset S} (hs : S ⊆ C)
    (h : Forest (restrictF F S) univ n M) : Forest F C n (M.map Subtype.val) := by
  induction h with
  | nil => exact .nil
  | add h _ ih =>
    rw [Multiset.map_add]
    refine .add ?_ ih
    cases h with
    | @point x _ => rw [Multiset.map_singleton];exact .point (hs x.property)
    | path h => exact .path (lift_line hs h)

lemma subscore (S : Finset V) (s : V → ℤ) :
    score (fun x : S => s x) univ.val = score s S.val :=
  congrArg Multiset.sum (Multiset.attach_map_val' S.val s)

variable [Fintype V]
lemma side_degree {m : ℕ} {L R : Finset V} {d : ℤ}
    (ha : Alt G univ s) (hl : ∀ z ∈ L, s z = d)
    (hr : ∀ z, s z = -d → z ∈ R)
    (hd : ∀ z, (19:ℝ)/20*m ≤ deg G.Adj univ z) :
    ∀ v ∈ L, (19:ℝ)/20*m ≤ ((nb G v ∩ R).card:ℝ) := by
  intro v hv
  apply (hd v).trans
  apply castle
  intro z hz
  have e : G.Adj v z := (mem_filter.mp hz).2
  exact mem_inter.mpr ⟨mem_nb.mpr e,hr _ (by linarith [hl v hv,ha v (mem_univ _) _ e])⟩

theorem full_cover {β : ℝ} (hβ : 0 < β) :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] (G : Graph W) (F : System G) (s : W → ℤ),
    2*N ≤ Fintype.card W → Alt G univ s → (∀ x, s x = 1 ∨ s x = -1) →
    score s univ.val = 0 → Dense G (19/40) → BoundedAt F ((Fintype.card W:ℝ)/5) →
    Cover F univ (β*Fintype.card W) := by
  obtain ⟨N,hN⟩ := Cross.balanced_covers hβ
  refine ⟨N,?_⟩
  intro W inst G F s hn ht hsg he hd hb
  let L := univ.filter fun z => s z = 1
  let R := univ.filter fun z => s z = -1
  have hl (z) (hz : z ∈ L) : s z = 1 := (mem_filter.mp hz).2
  have hr (z) (hz : z ∈ R) : s z = -1 := (mem_filter.mp hz).2
  have hu : Parts L R := by
    constructor
    · exact disjoint_left.mpr fun {z} h g => by linarith [hl z h,hr z g]
    · ext z;simp [L,R,hsg z]
  have hm : L.card = R.card := by
    rw [← hu.all,combine hu.dis,score_add] at he
    rw [score_const (a:=1) (fun z hz => hl z hz),score_const (a:=-1) (fun z hz => hr z hz)] at he
    change (L.card:ℤ)*1+(R.card:ℤ)*(-1) = 0 at he
    omega
  have hx : Fintype.card W = 2*L.card := by
    rw [← card_univ,← hu.all,card_union_of_disjoint hu.dis,hm,two_mul]
  have hd' : ∀ z, (19:ℝ)/20*L.card ≤ deg G.Adj univ z := by
    intro z
    specialize hd z
    rw [hx,Nat.cast_mul,Nat.cast_ofNat] at hd
    change _ ≤ ((nb G z).card:ℝ)
    linarith
  rw [hx,Nat.cast_mul,Nat.cast_ofNat] at hb ⊢
  rw [show (2:ℝ)*L.card/5 = 2/5*L.card by ring] at hb
  exact hN W G F L R L.card (by omega) hu.dis hu.all rfl hm.symm
    (side_degree ht hl (fun z h => mem_filter.mpr ⟨mem_univ _,h⟩) hd')
    (side_degree ht hr (fun z h => mem_filter.mpr ⟨mem_univ _,by simpa using h⟩) hd') hb

omit [Fintype V] in
lemma subdense {d : ℝ} (hd : ∀ z ∈ S, d*(S.card:ℝ) ≤ deg G.Adj S z) :
    Dense (restrictG G S) d := by
  intro x
  rw [Fintype.card_coe]
  apply (hd x x.property).trans
  have h : S.filter (G.Adj x.val) ⊆ (nb (restrictG G S) x).image Subtype.val := by
    intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨⟨y,hy⟩,mem_nb.mpr e,rfl⟩
  exact (castle h).trans (Nat.cast_le.mpr card_image_le)

theorem twin_cover {β : ℝ} (hβ : 0 < β) :
    ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : Graph V) (F : System G)
    (C S : Finset V) (s : V → ℤ) (cap : Ticket V → ℕ), 2*N ≤ S.card →
    S ⊆ C → Twin G C s → 100 ≤ (C.card:ℝ) → score s S.val = 0 →
    (∀ z ∈ S, 19/40*(S.card:ℝ) ≤ deg G.Adj S z) →
    BoundedAt F ((S.card:ℝ)/5) → Enough F C (1/100) (β*C.card) cap →
    Fits (Load F C (1/100)) cap 0 S.val := by
  obtain ⟨N,hN⟩ := full_cover (show 0 < β/2 by positivity)
  refine ⟨N,?_⟩
  intro W inst G F C S s cap hn hs ht hc he hd hb he'
  have hv := hN S (restrictG G S) (restrictF F S) (fun z => s z.val)
    (by rw [Fintype.card_coe];exact hn)
    (fun x _ y e => ht.alt x (hs x.property) y e)
    (fun x => ht.signs _) (by rw [subscore];exact he)
    (subdense hd) (by rw [Fintype.card_coe];exact restrict_bound hb S)
  rw [Fintype.card_coe] at hv
  obtain ⟨n,h1,h2⟩ := toForest (Subset.refl _) hv
  have hf := lift_forest hs h2
  have hv' : (univ : Finset S).val.map Subtype.val = S.val := Multiset.attach_map_val S.val
  rw [hv'] at hf
  have hb'' : BoundedAt F ((C.card:ℝ)/5) :=
    fun _ _ e => (hb _ _ e).trans (by linarith [castle hs])
  apply (twin_pack ht hb'' hc hf he).fit he'
  have hi := castle hs
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h1,mul_le_mul_of_nonneg_left hi hβ.le]
end Sharp.Link