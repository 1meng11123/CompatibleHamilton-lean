import Sharp.Pool
open Finset
open scoped Classical
noncomputable section
namespace Sharp
variable {V : Type} [Fintype V] {G : Graph V} {F : System G}
  {S T : Finset V} {C p B : ℝ} {c : V → ℝ} {R : V → Finset V} {K : ℕ}

/-- The first two entries store the current and previous vertices.
At order one the previous vertex is only used by the transition rule. -/
structure Trail (F : System G) (R : V → Finset V) (S T : Finset V) where
  a : ℕ → V
  sub : T ⊆ S
  pos : 1 ≤ T.card
  mem : ∀ i, i < T.card → a i ∈ T
  inj : ∀ i j, i < T.card → j < T.card → a i = a j → i = j
  edge : ∀ i, i+1 < T.card → G.Adj (a i) (a (i+1))
  ok : ∀ i, i+2 < T.card → ¬ F.bad (a (i+1)) (a i) (a (i+2))
  free : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → y ∉ R x

omit [Fintype V] in
lemma Trail.path (P : Trail F R S T) : PathOn F T := by
  let f : Fin T.card → V := fun i => P.a i.val
  have hinj : Function.Injective f := fun i j h => Fin.ext (P.inj _ _ i.isLt j.isLt h)
  refine ⟨card_pos.mp P.pos,f,hinj,?_,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact P.mem i i.isLt
    · simp [card_image_of_injective _ hinj]
  · intro i j he
    unfold f
    rw [← he]
    exact P.edge _ (by omega)
  · intro i j k he he'
    unfold f
    rw [← he',← he]
    exact P.ok _ (by omega)

def addHead (w : V) (a : ℕ → V) : ℕ → V
  | 0 => w
  | i+1 => a i

def Trail.prepend (P : Trail F R S T) (hR : ∀ x y, y ∈ R x → x ∈ R y)
    (w : V) (hw : w ∈ S) (hn : w ∉ T) (hu : w ∉ T.biUnion R)
    (he : G.Adj (P.a 0) w) (hc : ¬ F.bad (P.a 0) (P.a 1) w) :
    Trail F R S (insert w T) where
  a := addHead w P.a
  sub := insert_subset hw P.sub
  pos := by rw [card_insert_of_notMem hn];omega
  mem := by
    intro i hi
    rw [card_insert_of_notMem hn] at hi
    cases i with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (P.mem i (by omega))
  inj := by
    intro i j hi hj h
    rw [card_insert_of_notMem hn] at hi hj
    cases i <;> cases j <;> simp only [addHead,Nat.succ.injEq] at *
    · next j => exact False.elim (hn (h.symm ▸ P.mem j (by omega)))
    · next i => exact False.elim (hn (h ▸ P.mem i (by omega)))
    · next i j => exact P.inj i j (by omega) (by omega) h
  edge := by
    intro i hi
    rw [card_insert_of_notMem hn] at hi
    cases i with
    | zero => exact he.symm
    | succ i => exact P.edge i (by omega)
  ok := by
    intro i hi
    rw [card_insert_of_notMem hn] at hi
    cases i with
    | zero => exact fun h => hc (F.symm h)
    | succ i => exact P.ok i (by omega)
  free := by
    intro x hx y hy ne e
    rcases mem_insert.mp hx with rfl|h
    · rcases mem_insert.mp hy with rfl|h'
      · exact ne rfl
      · exact hu (mem_biUnion.mpr ⟨_,h',hR _ _ e⟩)
    rcases mem_insert.mp hy with rfl|h'
    · exact hu (mem_biUnion.mpr ⟨_,h,e⟩)
    exact P.free _ h _ h' ne e

namespace Pool
variable (Q : Pool F S C)
lemma choose_step (hc : ∀ v ∈ S, 0 ≤ c v) (hp : 0 < p)
    {j : ℕ} {u v : V} (hx : 0 < Q.weight u v)
    (hl : Q.loss c p (j+1) u v < B)
    (A : Finset V) (ha : A.card*(C/(S.card:ℝ)^2)*B < p) :
    ∃ w ∈ S, w ∉ A ∧ 0 < Q.q v u w ∧
      c w + Q.loss c p j v w ≤ Q.loss c p (j+1) u v := by
  by_contra! h
  let L := Q.loss c p (j+1) u v
  let f (w : V) := c w + Q.loss c p j v w
  have hn : 0 ≤ L := Q.loss_nn hc hp.le _ _ _
  have hb := hn.trans hl.le
  have hq : 0 ≤ C/(S.card:ℝ)^2 := (Q.nn v u v).trans (Q.cap v u v)
  have he : Q.weight u v * L = ∑ w ∈ S, Q.q v u w * f w + p := by
    unfold L f
    rw [loss,mul_div_cancel₀ _ hx.ne']
  have h1 : ∑ w ∈ S, Q.q v u w * L ≤
      ∑ w ∈ S, (Q.q v u w * f w + (if w ∈ A then C/(S.card:ℝ)^2 * B else 0)) := by
    refine sum_le_sum fun w hw => ?_
    split
    · exact le_add_of_nonneg_of_le (mul_nonneg (Q.nn _ _ _)
        (add_nonneg (hc w hw) (Q.loss_nn hc hp.le j v w))) (mul_le_mul (Q.cap _ _ _) hl.le hn hq)
    · next hwa =>
        rw [add_zero]
        rcases (Q.nn v u w).eq_or_lt with e|e
        · simp [← e]
        · exact mul_le_mul_of_nonneg_left (h w hw hwa e).le e.le
  rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h1
  have hsub : (S.filter (· ∈ A)).card ≤ A.card := card_le_card fun _ hh => (mem_filter.mp hh).2
  have h2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hsub) (mul_nonneg hq hb)
  unfold weight at he
  linarith only [he,h1,h2,ha]
end Pool
end Sharp