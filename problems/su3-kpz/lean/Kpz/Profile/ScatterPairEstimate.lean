import Kpz.Profile.ScatterShiftBound
import Kpz.Profile.ScatterBlockNorm
import Kpz.Profile.ScatterStripKernel

/-!
# The charge kernel on conjugate arguments

Only the second spin has to be conjugated. The resolvent bound for
this spin and the elementary contraction bound give a single inverse
power of the distance to the edge of the strip.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows.Gate Kpz.Lax Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter

open Cut

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def conjugatedBlock (W V : Matrix ι ι ℂ) (X : Matrix κ κ (Matrix ι ι ℂ)) :=
  Matrix.of fun i j => W * X i j * V

lemma conjugatedBlock_flatten (W V : Matrix ι ι ℂ) (X : Matrix κ κ (Matrix ι ι ℂ)) :
    flatten (conjugatedBlock W V X) = auxHom ι κ W * flatten X * auxHom ι κ V := by
  ext ⟨a,i⟩ ⟨b,j⟩
  change _ = blkM (auxHom _ _ W * flatten X * auxHom _ _ V) i j a b
  rw [auxHom_apply, auxHom_apply, blkM_mul_kron, blkM_kron_mul, flatten_block]
  rfl

lemma conjugatedBlock_contract (q : Matrix κ κ ℂ) (W V : Matrix ι ι ℂ)
    (X : Matrix κ κ (Matrix ι ι ℂ)) :
    contract q (conjugatedBlock W V X) = W * contract q X * V := by
  simp only [contract, conjugatedBlock, Matrix.of_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

lemma conjugated_contraction_bound (q : Matrix κ κ ℂ) (W V : Matrix ι ι ℂ)
    (X : Matrix κ κ (Matrix ι ι ℂ)) :
    ‖tauA (W * contract q X * V * contract q X)‖ ≤
      ((Fintype.card κ : ℝ)^2 * ‖q‖ * ‖auxHom ι κ W * flatten X * auxHom ι κ V‖) *
      ((Fintype.card κ : ℝ)^2 * ‖q‖ * ‖flatten X‖) := by
  have h := norm_contract q (conjugatedBlock W V X)
  rw [conjugatedBlock_flatten, conjugatedBlock_contract] at h
  exact (norm_normalized_trace _).trans ((norm_mul_le _ _).trans
    (mul_le_mul h (norm_contract q X) (norm_nonneg _) (by positivity)))

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)

lemma pairB_contract {q : Matrix (Fin d) (Fin d) ℂ} (ht : trace q = 0) :
    contract q R.pairB = siteHom ι ι (R.action q) := by
  rw [pairB, contract_map, centered, contract_sub, contract_smul, contract_one,
    ht, zero_smul, smul_zero, sub_zero]
  rfl

include ha in
lemma pairB_norm : ‖flatten R.pairB‖ = halfWidth a s := by
  apply scalar_square_norm
  · rw [Matrix.IsHermitian, flatten_adjoint, twoPoint_adjoint (R.pairB_quadratic ha.le)]
  · rw [← map_mul, (R.pairB_quadratic ha.le).square, map_smul, map_one]
  unfold halfWidth
  positivity

lemma conjugated_pairB {t : ℝ} (ht : |t| < 1) :
    ‖auxHom (ι × ι) (Fin d) (R.stripMatrix ha₀ ha (-(t:ℂ))) * flatten R.pairB *
      auxHom (ι × ι) (Fin d) (R.stripMatrix ha₀ ha (t:ℂ))‖ ≤
      3 * halfWidth a s / (1 - |t|) := by
  have h : |(t:ℂ).re| < 1 := ht
  have hv := R.exchange_transport ha₀ ha h
  have hc := R.exchange_commutes ha₀ ha h
  rw [← R.stripMatrix_eq ha₀ ha h] at hv hc
  refine hv.second_bound hc ?_ ?_ (R.total_hermitian ha.le) (R.total_gap ha₀ ha) ht
    (R.pairB_norm ha).le (R.relativeSpin_norm ha.le)
  · rw [← map_mul, R.strip_inverse ha₀ ha h, map_one]
  rw [totalSpin, relativeSpin, pairZ, pairY, map_add, map_sub]
  module

lemma halfWidth_bound (ha : a < d) (hs : 1 ≤ s) :
    halfWidth a s ≤ ((d:ℝ)+1) * s := by
  have h₁ : (a:ℝ) ≤ d := by exact_mod_cast ha.le
  have h₂ : (1:ℝ) ≤ s := by exact_mod_cast hs
  rw [halfWidth]
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

include hs in
theorem holomorphicPair_bound {q : Matrix (Fin d) (Fin d) ℂ} (ht : trace q = 0)
    {v : ℂ} (hv : v ∈ strip) :
    ‖R.holomorphicPair ha₀ ha q (conj v) v‖ ≤
      3 * (d:ℝ)^4 * (d+1:ℝ)^2 * ‖q‖^2 * s^2 / (1-2*|v.im|) := by
  let t := -2 * v.im
  have he : exchangeParam (conj v) v = (t:ℂ) := by
    apply Complex.ext <;> simp [exchangeParam, t, Complex.mul_re, Complex.mul_im]
    ring
  have ht' : |t| = 2 * |v.im| := by rw [show t = _ from rfl, abs_mul, abs_neg, abs_of_pos
    (show (0:ℝ) < 2 by norm_num)]
  have hl : |t| < 1 := by
    change |v.im| < 1/2 at hv
    rw [ht']
    linarith
  dsimp only [holomorphicPair]
  rw [he, ← R.pairB_contract ht]
  refine (conjugated_contraction_bound _ _ _ _).trans ?_
  rw [Fintype.card_fin, R.pairB_norm ha, ← ht']
  have hδ : 0 < 1 - |t| := sub_pos.mpr hl
  have hw := halfWidth_bound ha hs
  have hr : 0 ≤ halfWidth a s := by unfold halfWidth; positivity
  have hu := (R.conjugated_pairB ha₀ ha hl).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num)) hδ.le)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end RectangleModule

end Kpz.Profile.Scatter
