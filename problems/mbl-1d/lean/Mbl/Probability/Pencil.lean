module

public import Mbl.Probability.Packing
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Pair separation for Hermitian matrix families

The argument below uses only eigenvector equations at the parameter values
under comparison. It applies to repeated eigenvalues and to two different
Hamiltonians at the same parameter. It detects a transition matrix element
as well as a difference of expectations. In the affine case the number of
intervals required is at most twice the product of the two dimensions.
-/

@[expose] public section
noncomputable section

open Finset Matrix Module
open scoped InnerProductSpace

namespace Mbl.Probability

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]

/-- A real eigenvalue and a normalized eigenvector. -/
structure State (A : Matrix ι ι ℂ) where
  energy : ℝ
  vec : ι → ℂ
  unit : star vec ⬝ᵥ vec = 1
  eigen : A *ᵥ vec = (energy : ℂ) • vec

/-- The matrix element with row x and column y. -/
def elem (x : ι → ℂ) (A : Matrix ι ι ℂ) (y : ι → ℂ) : ℂ :=
  star x ⬝ᵥ A *ᵥ y

private lemma norm_unit {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  change Real.sqrt (Complex.re (star x ⬝ᵥ x)) = _
  simp [hx]

lemma State.overlap_le_one {A C : Matrix ι ι ℂ} (p : State A) (u : State C) :
    ‖star p.vec ⬝ᵥ u.vec‖ ≤ 1 := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 p.vec : EuclideanSpace ℂ ι) (WithLp.toLp 2 u.vec)
  rw [norm_unit p.unit, norm_unit u.unit, one_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma State.elem_left {A : Matrix ι ι ℂ} (p : State A)
    (hA : A.IsHermitian) (x : ι → ℂ) :
    elem p.vec A x = (p.energy : ℂ) * (star p.vec ⬝ᵥ x) := by
  have hp := star_mulVec A p.vec
  rw [hA.eq, p.eigen, star_smul] at hp
  simp only [Complex.star_def, Complex.conj_ofReal] at hp
  rw [elem, dotProduct_mulVec, ← hp, smul_dotProduct, smul_eq_mul]

lemma State.elem_right {A : Matrix ι ι ℂ} (p : State A) (x : ι → ℂ) :
    elem x A p.vec = (p.energy : ℂ) * (star x ⬝ᵥ p.vec) := by
  rw [elem, p.eigen, dotProduct_smul, smul_eq_mul]

/-- A divided difference with finitely many scalar functions of the second
parameter. The affine example has a single constant scalar function. -/
def divided (w : ℝ → τ → ℂ) (L : ℝ → τ → Matrix ι ι ℂ) (s t : ℝ) :=
  ∑ a, w t a • L s a

/-- Hermitian families whose divided differences have a common finite
expansion in the functions w. -/
structure Pencil (ι : Type*) {τ : Type*} [Fintype τ] (w : ℝ → τ → ℂ) where
  H : ℝ → Matrix ι ι ℂ
  L : ℝ → τ → Matrix ι ι ℂ
  hermitian : ∀ s, (H s).IsHermitian
  difference : ∀ s t, H s - H t = ((s - t : ℝ) : ℂ) • divided w L s t

namespace Pencil

variable {w : ℝ → τ → ℂ} (P : Pencil ι w) (Q : Pencil κ w)

/-- The divided difference evaluated on the diagonal in parameter space. -/
def slope (s : ℝ) := divided w P.L s s

private lemma left_difference (s t : ℝ) (p : State (P.H s)) (u : State (P.H t)) :
    ((s - t : ℝ) : ℂ) * elem p.vec (divided w P.L s t) u.vec =
       ((p.energy - u.energy : ℝ) : ℂ) * (star p.vec ⬝ᵥ u.vec) := by
  have h : elem p.vec (P.H s - P.H t) u.vec =
      elem p.vec (P.H s) u.vec - elem p.vec (P.H t) u.vec := by
    rw [elem, sub_mulVec, dotProduct_sub]; rfl
  rw [p.elem_left (P.hermitian s), u.elem_right, ← sub_mul, ← Complex.ofReal_sub,
      P.difference] at h
  rw [elem, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact h

private lemma right_difference (s t : ℝ) (q : State (Q.H s)) (z : State (Q.H t)) :
    ((s - t : ℝ) : ℂ) * elem z.vec (divided w Q.L s t) q.vec =
       ((q.energy - z.energy : ℝ) : ℂ) * (star z.vec ⬝ᵥ q.vec) := by
  have h : elem z.vec (Q.H s - Q.H t) q.vec =
      elem z.vec (Q.H s) q.vec - elem z.vec (Q.H t) q.vec := by
    rw [elem, sub_mulVec, dotProduct_sub]; rfl
  rw [q.elem_right, z.elem_left (Q.hermitian t), ← sub_mul, ← Complex.ofReal_sub,
      Q.difference] at h
  rw [elem, smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  exact h

/-- The matrix element of X ↦ B X - X D from the outer product of u,z
to that of p,q. -/
def test (B : Matrix ι ι ℂ) (D : Matrix κ κ ℂ)
    (p : ι → ℂ) (q : κ → ℂ) (u : ι → ℂ) (z : κ → ℂ) : ℂ :=
  elem p B u * (star z ⬝ᵥ q) - (star p ⬝ᵥ u) * elem z D q

/-- Two near pairs with a large matrix element of the divided difference
on the diagonal. The two pairs are allowed to coincide. -/
structure Witness (s δ η : ℝ) where
  p : State (P.H s)
  q : State (Q.H s)
  u : State (P.H s)
  z : State (Q.H s)
  row_gap : |p.energy - q.energy| ≤ δ
  col_gap : |u.energy - z.energy| ≤ δ
  visible : η ≤ ‖test (P.slope s) (Q.slope s) p.vec q.vec u.vec z.vec‖

/-- The field values at which the near pairs can be distinguished. -/
def exceptional (δ η : ℝ) : Set ℝ := {s | Nonempty (P.Witness Q s δ η)}

private lemma cross (s t δ η : ℝ) (v : P.Witness Q s δ η) (v' : P.Witness Q t δ η) :
    ‖test (divided w P.L s t) (divided w Q.L s t)
      v.p.vec v.q.vec v'.u.vec v'.z.vec‖ * |s - t| ≤ 2 * δ := by
  let b := star v.p.vec ⬝ᵥ v'.u.vec
  let c := star v'.z.vec ⬝ᵥ v.q.vec
  let g := v.p.energy - v.q.energy - (v'.u.energy - v'.z.energy)
  have hk : ((s - t : ℝ) : ℂ) * test (divided w P.L s t) (divided w Q.L s t)
      v.p.vec v.q.vec v'.u.vec v'.z.vec = (g : ℂ) * b * c := by
    rw [test, mul_sub, ← mul_assoc, left_difference P, mul_left_comm _ (star _ ⬝ᵥ _),
      right_difference Q]
    dsimp only [g, b, c]
    push_cast
    ring
  have hg : |g| ≤ 2 * δ := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add v.row_gap v'.col_gap)
  rw [mul_comm, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, hk, norm_mul,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity) (v'.z.overlap_le_one v.q)).trans
    ((mul_le_of_le_one_right (abs_nonneg g) (v.p.overlap_le_one v'.u)).trans hg)


variable {J : Type*} {δ η : ℝ}

/-- All sampled columns factor through a space with one rectangular matrix
for each scalar function in the expansion. -/
private def evaluation (s : J → ℝ) (v : ∀ j, P.Witness Q (s j) δ η) :
    (τ → Matrix ι κ ℂ) →ₗ[ℂ] EuclideanSpace ℂ J where
  toFun X := WithLp.toLp 2 fun i => ∑ a,
    (((star (v i).p.vec ᵥ* P.L (s i) a) ᵥ* X a) ⬝ᵥ (v i).q.vec -
      (star (v i).p.vec ᵥ* X a) ⬝ᵥ Q.L (s i) a *ᵥ (v i).q.vec)
  map_add' X Y := by
    ext i
    simp only [Pi.add_apply, PiLp.add_apply,
      vecMul_add, add_dotProduct, add_sub_add_comm, Finset.sum_add_distrib]
  map_smul' r X := by
    ext i
    simp only [Pi.smul_apply, PiLp.smul_apply, RingHom.id_apply,
      vecMul_smul, smul_dotProduct, ← smul_sub, ← Finset.smul_sum]

private def column (t : ℝ) (v : P.Witness Q t δ η) : τ → Matrix ι κ ℂ :=
  fun a => w t a • vecMulVec v.u.vec (star v.z.vec)

private lemma evaluation_column (s : J → ℝ) (v : ∀ j, P.Witness Q (s j) δ η) (i j : J) :
    P.evaluation Q s v (P.column Q (s j) (v j)) i =
      test (divided w P.L (s i) (s j)) (divided w Q.L (s i) (s j))
        (v i).p.vec (v i).q.vec (v j).u.vec (v j).z.vec := by
  simp only [evaluation, column, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
    vecMul_smul, vecMul_vecMulVec, smul_vecMul, smul_dotProduct, smul_eq_mul, test,
    elem, divided, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    sum_mul, mul_sum, ← sum_sub_distrib, dotProduct_mulVec]
  exact sum_congr rfl fun a _ => by ring

/-- The set of fields with distinguishable near pairs is covered by at most
twice the product of the dimensions and the number of scalar functions.
No assumptions about the spacing of any other pair are imposed. -/
theorem exceptional_cover (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : Finset ℝ, t.card ≤ 2 * (Fintype.card τ * (Fintype.card ι * Fintype.card κ)) ∧
      ↑t ⊆ P.exceptional Q δ η ∧
      P.exceptional Q δ η ⊆ ⋃ x ∈ t, Set.Icc (x - 4 * δ / η) (x + 4 * δ / η) := by
  apply finite_interval_cover (by positivity)
  intro t ht hsep
  let s : t → ℝ := fun x => x.val
  let v (j : t) : P.Witness Q (s j) δ η :=
    Classical.choice (ht j.property)
  have h := separated_card_le s (P.evaluation Q s v)
    (fun j => P.column Q (s j) (v j)) hδ hη
    (fun i j hne => hsep i.property j.property (fun heq => hne (Subtype.ext heq)))
    (fun j => by rw [evaluation_column]; exact (v j).visible)
    (fun i j => by rw [evaluation_column]; exact cross P Q _ _ _ _ (v i) (v j))
  simpa only [Fintype.card_coe, finrank_pi_fintype, finrank_matrix, finrank_self,
    mul_one, sum_const, card_univ, smul_eq_mul] using h


/-- A difference of expectations between levels of two families, including
levels in different symmetry sectors. -/
lemma mem_exceptional_of_expectation {s : ℝ} (p : State (P.H s)) (q : State (Q.H s))
    (hg : |p.energy - q.energy| ≤ δ)
    (hv : η ≤ ‖elem p.vec (P.slope s) p.vec - elem q.vec (Q.slope s) q.vec‖) :
    s ∈ P.exceptional Q δ η := by
  exact ⟨⟨p, q, p, q, hg, hg, by simp only [test, p.unit, q.unit, one_mul, mul_one]; exact hv⟩⟩

/-- One off-diagonal matrix element suffices to detect a near pair. -/
lemma mem_exceptional_of_transition {s : ℝ} (p q : State (P.H s))
    (hg : |p.energy - q.energy| ≤ δ) (ho : star p.vec ⬝ᵥ q.vec = 0)
    (hv : η ≤ ‖elem p.vec (P.slope s) q.vec‖) :
    s ∈ P.exceptional P δ η := by
  refine ⟨⟨p, q, q, q, hg, ?_, ?_⟩⟩
  · rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans hg
  · simpa only [test, q.unit, ho, mul_one, zero_mul, sub_zero] using hv

/-- An affine Hermitian family with real parameter. -/
def affine (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Pencil ι (fun _ (_ : Unit) => (1 : ℂ)) where
  H s := A + (s : ℂ) • B
  L _ _ := B
  hermitian s := hA.add (hB.smul (by simp [IsSelfAdjoint]))
  difference s t := by
    simp only [divided, Fintype.sum_unique, one_smul, Complex.ofReal_sub, sub_smul]
    abel

omit [Fintype ι] in
@[simp]
lemma affine_slope (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) : (affine A B hA hB).slope s = B := by
  simp [slope, divided, affine]

end Pencil

/-- A gap with an orthogonal eigenvector pair detected by a Hermitian
observable through the difference of expectations or a transition. -/
def Visible (H B : Matrix ι ι ℂ) (δ η : ℝ) : Prop :=
  ∃ p q : State H, |p.energy - q.energy| ≤ δ ∧ star p.vec ⬝ᵥ q.vec = 0 ∧
    (η ≤ ‖elem p.vec B p.vec - elem q.vec B q.vec‖ ∨ η ≤ ‖elem p.vec B q.vec‖)

theorem visible_subset {w : ℝ → τ → ℂ} (P : Pencil ι w) (δ η : ℝ) :
    {s | Visible (P.H s) (P.slope s) δ η} ⊆ P.exceptional P δ η := by
  rintro s ⟨p, q, hg, ho, hv | hv⟩
  · exact P.mem_exceptional_of_expectation P p q hg hv
  · exact P.mem_exceptional_of_transition p q hg ho hv

/-- A covering version of the pair-Wegner bound for a Hermitian pencil.
The same intervals work for expectation and transition tests. -/
theorem affine_pair_cover (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ t : Finset ℝ, t.card ≤ 2 * (Fintype.card ι) ^ 2 ∧
      {s : ℝ | Visible (A + (s : ℂ) • B) B δ η} ⊆
        ⋃ x ∈ t, Set.Icc (x - 4 * δ / η) (x + 4 * δ / η) := by
  let P := Pencil.affine A B hA hB
  obtain ⟨t, ht, _, hc⟩ := P.exceptional_cover P hδ hη
  refine ⟨t, by simpa only [Fintype.card_unit, one_mul, sq] using ht, ?_⟩
  refine Set.Subset.trans ?_ ((visible_subset P δ η).trans hc)
  intro s hs
  change Visible (P.H s) (P.slope s) δ η
  rw [show P.slope s = B from Pencil.affine_slope _ _ _ _ _]
  exact hs

end Mbl.Probability

