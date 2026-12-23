import Sharp.Double
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {M : V → Finset V} {k : V → Tag}
variable {d l : ℝ}

def IndependenceBound (G : Graph V) (b : ℝ) :=
  ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → (S.card : ℝ) ≤ b * Fintype.card V

lemma A_bound {b : ℝ} (hk : Legal G M k) (hi : IndependenceBound G b) :
    mass k Tag.A ≤ b * Fintype.card V := by
  have h := hi (univ.filter fun v => (k v).hi = -1) (by
    intro x hx y hy e
    have := adjacent_hi hk e
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at this
    norm_num at this)
  simpa [mass,Tag.A] using h

private lemma normalize {z w q n : ℝ} (hn : 0 < n)
    (h : z * (d*n-w) < q * (l*n)) : z/n * (d-w/n) < l * (q/n) := by
  field_simp
  linarith

theorem deficit (hn : (0:ℝ) < Fintype.card V) (hd : Dense G d)
    (hl : 0 < l) (hm : ∀ v, ((M v).card : ℝ) ≤ l*Fintype.card V)
    (hk : Legal G M k) (hw : ∑ x, (k x).W < 0) :
    ∃ s : Deficit d l, s.a = mass k Tag.A / Fintype.card V := by
  let n : ℝ := Fintype.card V
  have hw' : mass k Tag.W < 0 := by unfold mass; exact_mod_cast hw
  have h0 : 0 ≤ mass k Tag.A := sum_nonneg fun x _ => by exact_mod_cast (k x).local_bounds.1
  have h1 : mass k Tag.A ≤ mass k Tag.R :=
    sum_le_sum fun x _ => by exact_mod_cast (k x).local_bounds.2.1
  have h2 : mass k Tag.R ≤ mass k Tag.P :=
    sum_le_sum fun x _ => by exact_mod_cast (k x).local_bounds.2.2.1
  have h3 : mass k Tag.P + mass k Tag.E ≤ n := by
    have h : ∑ x, (((k x).P:ℝ)+(k x).E) ≤ ∑ _x : V, (1:ℝ) :=
      sum_le_sum fun x _ => by exact_mod_cast (k x).local_bounds.2.2.2.1
    simpa [mass,sum_add_distrib,n] using h
  have h4 : 0 ≤ mass k Tag.E := sum_nonneg fun x _ => by
    exact_mod_cast (k x).local_bounds.2.2.2.2.1
  have h5 : 2*mass k Tag.E ≤ mass k Tag.A + mass k Tag.R + mass k Tag.W := by
    unfold mass
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun x _ => by exact_mod_cast (k x).local_bounds.2.2.2.2.2.1
  have hcP : mass k Tag.cP = 2*mass k Tag.P - 2*mass k Tag.E + mass k Tag.W := by
    simp [mass,Tag.cP,sum_add_distrib,sum_sub_distrib,mul_sum]
  have hcR : mass k Tag.cR = mass k Tag.R + n - 3*mass k Tag.E + mass k Tag.W := by
    simp [mass,Tag.cR,sum_add_distrib,sum_sub_distrib,mul_sum,n]
  have hs := double_count (k:=k) hd hm Tag.P Tag.cP
    (fun z => le_trans z.local_bounds.1 (le_trans z.local_bounds.2.1 z.local_bounds.2.2.1))
    (fun z => z.local_bounds.2.2.2.2.2.2.1)
    (fun x y e => (Tag.marks _ _ (bit_cases M x y) (bit_cases M y x) (hk x y e)).1)
  have hb := double_count (k:=k) hd hm Tag.R Tag.cR
    (fun z => le_trans z.local_bounds.1 z.local_bounds.2.1)
    (fun z => z.local_bounds.2.2.2.2.2.2.2)
    (fun x y e => (Tag.marks _ _ (bit_cases M x y) (bit_cases M y x) (hk x y e)).2)
  refine ⟨⟨mass k Tag.P/n,mass k Tag.R/n,mass k Tag.E/n,mass k Tag.A/n,
    div_nonneg h4 hn.le,div_nonneg h0 hn.le,div_le_div_of_nonneg_right h1 hn.le,
    div_le_div_of_nonneg_right h2 hn.le,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [← add_div,div_le_one hn]; exact h3
  · rw [← add_div,← mul_div_assoc,div_lt_div_iff_of_pos_right hn]; linarith
  · have he := normalize hn (hs.trans_lt (mul_lt_mul_of_pos_right
      (show mass k Tag.cP < 2*(mass k Tag.P-mass k Tag.E) by linarith) (mul_pos hl hn)))
    rw [mul_div_assoc,sub_div] at he
    linarith only [he]
  · have he := normalize hn (hb.trans_lt (mul_lt_mul_of_pos_right
      (show mass k Tag.cR < mass k Tag.R+n-3*mass k Tag.E by linarith) (mul_pos hl hn)))
    rw [sub_div,add_div,mul_div_assoc,show n/(Fintype.card V:ℝ) = 1 from div_self hn.ne'] at he
    exact he
  · intro ha
    have : 0 < mass k Tag.A := (div_pos_iff_of_pos_right hn).mp ha
    rw [div_le_iff₀ hn]
    linarith [sparse_rows hk hd this]

theorem clone_normal (hn : (0:ℝ) < Fintype.card V) (hd : Dense G d)
    (hlo : 1/2 ≤ d) (hu : d < 1)
    (hm : ∀ v, ((M v).card : ℝ) ≤ f d*Fintype.card V) : Paired G M := by
  by_contra h
  obtain ⟨k,hk,hw⟩ := hall_tags h
  obtain ⟨s,_⟩ := deficit hn hd (f_bounds hlo hu).1 hm hk hw
  exact s.normal hlo (f_bounds hlo hu).1.le le_rfl

theorem clone_robust {κ ε τ : ℝ} (hn : (0:ℝ) < Fintype.card V)
    (hd : Dense G (1/2-τ)) (hi : IndependenceBound G (1/2-κ))
    (hk : 0 < κ) (he : 0 < ε) (he' : ε < 1/6) (ht0 : 0 ≤ τ) (hτ : τ ≤ κ/4)
    (hε : τ ≤ ε) (hκε : τ ≤ κ*ε/4)
    (hm : ∀ v, ((M v).card : ℝ) ≤ (1/6-ε)*Fintype.card V) : Paired G M := by
  by_contra h
  obtain ⟨k,hk',hw⟩ := hall_tags h
  obtain ⟨s,hs⟩ := deficit hn hd (by linarith : 0 < 1/6-ε) hm hk' hw
  have ha := (div_le_iff₀ hn).mpr (A_bound hk' hi)
  rw [← hs] at ha
  exact s.robust rfl ha hk he ht0 hτ hε hκε (by linarith) le_rfl
end Sharp