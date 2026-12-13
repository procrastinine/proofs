import Kpz.Profile.ScatterFusionGate
import Kpz.Profile.ScatterPairMetric

/-!
# The ordered product and its positive similarity transform

With conjugate arguments u ± it/2 the two rectangular factors have
a common real normalization. Similarity by the square root of the
exchange matrix gives exactly the explicit unitary formula.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A B V Z Y : Matrix ι ι ℂ} {t r : ℝ}

def orderedGate (A B : Matrix ι ι ℂ) (r u t : ℝ) :=
  (pairDen r u t : ℂ)⁻¹ •
    ((upperPoint u t • 1 + Complex.I • A) * (conj (upperPoint u t) • 1 + Complex.I • B))

lemma orderedGate_eq (ha : A * A = ((r : ℂ)^2) • 1)
    (hb : B * B = ((r : ℂ)^2) • 1) (u t : ℝ) :
    orderedGate A B r u t = (pairDen r u t : ℂ)⁻¹ •
      (fusionEven (A+B) r u t + fusionOdd (A+B) ((A+B + (t : ℂ) • 1) * (A-B)) u) := by
  rw [orderedGate]
  congr 1
  simp only [fusionEven, fusionOdd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ha, hb, upperPoint, map_add, map_mul,
    Complex.conj_I, map_div₀, Complex.conj_ofReal, map_ofNat]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  push_cast

  have h₀ : ((u : ℂ) + Complex.I * ((t : ℂ)/2)) *
      ((u : ℂ) + -Complex.I * ((t : ℂ)/2)) = (u : ℂ)^2 + (t : ℂ)^2/4 := by
    linear_combination -(t:ℂ)^2 / 4 * hI
  have h₁ : ((u : ℂ) + Complex.I * ((t : ℂ)/2)) * Complex.I =
      Complex.I * (u : ℂ) - (t : ℂ)/2 := by linear_combination (t:ℂ) / 2 * hI
  have h₂ : Complex.I * ((u : ℂ) + -Complex.I * ((t : ℂ)/2)) =
      Complex.I * (u : ℂ) + (t : ℂ)/2 := by linear_combination -(t:ℂ) / 2 * hI
  simp only [smul_add, smul_smul]
  rw [(mul_comm _ _).trans h₀, (mul_comm _ _).trans h₁, (mul_comm _ _).trans h₂, hI]
  module

lemma fusion_similarity (hv : V.PosDef) (hc : Commute V Z)
    (hZ : Z.IsHermitian) (ha : Z * Y = -(Y * Z)) (hg : AwayFromZero Z)
    (ht : |t| < 1) (hr : RelativeTransport V Z Y t) (r u : ℝ) :
    CFC.sqrt V * (fusionEven Z r u t + fusionOdd Z ((Z + (t : ℂ) • 1) * Y) u) =
      fusionNumerator Z Y r u t * CFC.sqrt V := by
  have he : Commute (CFC.sqrt V) Z := hc.cfcₙ_nnreal NNReal.sqrt
  have h₁ : Commute (CFC.sqrt V) (fusionEven Z r u t) :=
    ((Commute.one_right _).smul_right _).sub_right ((he.mul_right he).smul_right _)
  have h₂ := hr.sqrt_relation hc ha hZ ht hg hv
  conv_rhs => rw [fusionNumerator, Matrix.add_mul]
  rw [Matrix.mul_add, h₁.eq]
  apply congrArg (fun X => fusionEven Z r u t * CFC.sqrt V + X)
  conv_rhs => rw [fusionOdd, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
  rw [fusionOdd, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, he.eq, h₂]
  rfl

namespace RectangleModule

variable [Nonempty ι] {d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

def pairedGate (u t : ℝ) := fusionGate R.totalSpin R.relativeSpin (halfWidth a s) u t

def pairProduct (u t : ℝ) :=
  orderedGate (flatten R.pairA) (flatten R.pairB) (halfWidth a s) u t

lemma rectangular_square (ha : a ≤ d) :
    R.totalSpin * R.totalSpin + R.relativeSpin * R.relativeSpin =
      ((2 * (halfWidth a s : ℂ))^2) • 1 := by
  rw [R.spin_square ha, halfWidth]
  push_cast
  module

lemma width_ge_one (ha₀ : 1 ≤ a) (hs : 1 ≤ s) : 1 ≤ halfWidth a s := by
  rw [halfWidth]
  have : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  linarith

include ha₀ ha in
theorem pairedGate_unitary (hs : 1 ≤ s) (ht : |t| ≤ 1) (u : ℝ) :
    (R.pairedGate u t)ᴴ * R.pairedGate u t = 1 :=
  fusionGate_unitary (R.anticommutation ha.le) (R.total_hermitian ha.le)
    (R.relative_hermitian ha.le) (R.total_gap ha₀ ha) (R.rectangular_square ha.le)
    (width_ge_one ha₀ hs) ht u

lemma pairProduct_eq (u t : ℝ) (ha : a ≤ d) :
    R.pairProduct u t = (pairDen (halfWidth a s) u t : ℂ)⁻¹ •
      (fusionEven R.totalSpin (halfWidth a s) u t +
        fusionOdd R.totalSpin ((R.totalSpin + (t : ℂ) • 1) * R.relativeSpin) u) := by
  rw [pairProduct, totalSpin, relativeSpin, pairZ, pairY, map_add, map_sub]
  apply orderedGate_eq
  · rw [← map_mul, (R.pairA_quadratic ha).square, map_smul, map_one]
  rw [← map_mul, (R.pairB_quadratic ha).square, map_smul, map_one]

theorem pairedGate_similarity (ht : |(t : ℂ).re| < 1) (u : ℝ) :
    let D := auxHom (ι × ι) (Fin d) (CFC.sqrt (R.exchangeMatrix ha₀ ha ht))
    D * R.pairProduct u t = R.pairedGate u t * D := by
  have hP := R.exchange_posDef ha₀ ha ht
  have hV : (auxHom (ι × ι) (Fin d) (R.exchangeMatrix ha₀ ha ht)).PosDef :=
    hP.kronecker Matrix.PosDef.one
  dsimp only
  rw [← sqrt_lift hP, R.pairProduct_eq u t ha.le, pairedGate, fusionGate, Matrix.mul_smul,
    Matrix.smul_mul, fusion_similarity (t := t) hV (R.exchange_commutes ha₀ ha ht)
      (R.total_hermitian ha.le) (R.anticommutation ha.le) (R.total_gap ha₀ ha) ht
      (R.exchange_transport ha₀ ha ht)]

end RectangleModule

end Kpz.Profile.Scatter
