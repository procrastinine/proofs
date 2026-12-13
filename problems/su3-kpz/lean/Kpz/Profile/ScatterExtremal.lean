import Kpz.Profile.ScatterCyclic

/-!
# Highest weights of the two orders

For two commuting auxiliary actions the highest vector of each is a
common highest vector on the product. In a diagonal entry of their
matrix product only the diagonal intermediate index contributes. Thus
the weights in either order are the same sum and product. The adjoint
calculation gives the corresponding bra identities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [LinearOrder d]
  {X Y : Matrix d d (Matrix ι ι ℂ)} {ξ : ι → ℂ} {a b : d → ℂ}

/-- Highest-weight equations in the transposed matrix convention. -/
structure Extremal (X : Matrix d d (Matrix ι ι ℂ)) (ξ : ι → ℂ) (a : d → ℂ) : Prop where
  diag : ∀ i, X i i *ᵥ ξ = a i • ξ
  kill : ∀ i j, j < i → X i j *ᵥ ξ = 0

namespace Extremal

lemma add (h : Extremal X ξ a) (g : Extremal Y ξ b) : Extremal (X + Y) ξ (a + b) where
  diag i := by rw [Matrix.add_apply, add_mulVec, h.diag, g.diag, Pi.add_apply, add_smul]
  kill i j hij := by rw [Matrix.add_apply, add_mulVec, h.kill i j hij, g.kill i j hij, add_zero]

lemma shift (h : Extremal X ξ a) (c : ℂ) :
    Extremal (X - c • 1) ξ (fun i => a i - c) where
  diag i := by rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, sub_mulVec, h.diag,
    smul_mulVec, one_mulVec, sub_smul]
  kill i j hij := by
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij.ne', smul_zero, sub_zero,
      h.kill i j hij]

lemma mul (h : Extremal X ξ a) (g : Extremal Y ξ b) (hc : Independent X Y) :
    Extremal (X * Y) ξ (a * b) := by
  have h₁ (i j k : d) (hk : k < i) : (X i k * Y k j) *ᵥ ξ = 0 := by
    rw [(hc i k k j).eq, ← mulVec_mulVec, h.kill i k hk, mulVec_zero]
  have h₂ (i j k : d) (hk : j < k) : (X i k * Y k j) *ᵥ ξ = 0 := by
    rw [← mulVec_mulVec, g.kill k j hk, mulVec_zero]
  constructor
  · intro i
    rw [Matrix.mul_apply, sum_mulVec, Finset.sum_eq_single i]
    · rw [← mulVec_mulVec, g.diag, mulVec_smul, h.diag, smul_smul, Pi.mul_apply, mul_comm]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hki | hki
      · exact h₁ i i k hki
      exact h₂ i i k hki
    simp
  intro i j hij
  rw [Matrix.mul_apply, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases lt_or_ge k i with hk | hk
  · exact h₁ i j k hk
  exact h₂ i j k (hij.trans_le hk)

lemma bra (h : Extremal Xᴴ ξ (star a)) {i j : d} (hij : i ≤ j) (Z : Matrix ι ι ℂ) :
    vectorState ξ (X i j * Z) = (if i = j then a i else 0) * vectorState ξ Z := by
  change star ξ ⬝ᵥ (X i j * Z) *ᵥ ξ = _ * (star ξ ⬝ᵥ Z *ᵥ ξ)
  rw [← mulVec_mulVec, ← conjTranspose_conjTranspose (X i j), ← dot_mulVec_conj]
  rcases hij.eq_or_lt with he | hl
  · subst j
    have h₁ : (X i i)ᴴ *ᵥ ξ = star (a i) • ξ := h.diag i
    rw [h₁, star_smul, star_star, smul_dotProduct, smul_eq_mul, ite_eq_left rfl]
  have h₁ : (X i j)ᴴ *ᵥ ξ = 0 := h.kill j i hl
  rw [h₁, star_zero, zero_dotProduct, ite_eq_right hl.ne, zero_mul]

end Extremal

def pencilWeight (a b : d → ℂ) (x : Letter d) : ℂ :=
  if x.i = x.j then
    match x.mode with
    | .linear => a x.i
    | .constant => b x.i
  else 0

lemma Pencil.highest {P : Pencil d (Matrix ι ι ℂ)}
    (hξ : star ξ ⬝ᵥ ξ = 1)
    (hs : Extremal P.S ξ a) (hc : Extremal P.C ξ b)
    (hs' : Extremal P.Sᴴ ξ (star a)) (hc' : Extremal P.Cᴴ ξ (star b)) :
    P.Highest (vectorState ξ) (pencilWeight a b) := by
  constructor
  · change star ξ ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ ξ = 1
    rwa [one_mulVec]
  · rintro ⟨m, i, j⟩ hij Z
    cases m
    · exact hs'.bra hij Z
    exact hc'.bra hij Z
  rintro x hji Z
  have he : P.entry x *ᵥ ξ = 0 := by
    obtain ⟨m, i, j⟩ := x
    cases m
    · exact hs.kill i j hji
    exact hc.kill i j hji
  change star ξ ⬝ᵥ (Z * P.entry x) *ᵥ ξ = 0
  rw [← mulVec_mulVec, he, mulVec_zero, dotProduct_zero]

lemma Independent.adjoint (h : Independent X Y) : Independent Yᴴ Xᴴ := by
  intro i j k l
  have he := congrArg Matrix.conjTranspose (h l k j i).eq
  rw [conjTranspose_mul, conjTranspose_mul] at he
  exact he

def pencil (X Y : Matrix d d (Matrix ι ι ℂ)) :
    Pencil d (Matrix ι ι ℂ) := ⟨X + Y, X * Y⟩

lemma pencil_highest (hc : Independent X Y)
    (hξ : star ξ ⬝ᵥ ξ = 1) (hx : Extremal X ξ a) (hy : Extremal Y ξ b)
    (hx' : Extremal Xᴴ ξ (star a)) (hy' : Extremal Yᴴ ξ (star b)) :
    (pencil X Y).Highest (vectorState ξ) (pencilWeight (a + b) (a * b)) := by
  refine Pencil.highest hξ (hx.add hy) (hx.mul hy hc) ?_ ?_
  · change Extremal (X + Y)ᴴ _ _
    rw [conjTranspose_add, star_add]
    exact hx'.add hy'
  change Extremal (X * Y)ᴴ _ _
  rw [conjTranspose_mul, star_mul]
  exact hy'.mul hx' hc.adjoint

end Kpz.Profile.Scatter
