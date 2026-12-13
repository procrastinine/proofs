import Kpz.Profile.ScatterGaugeTranslation
import Kpz.Profile.ScatterGaugeExponential
import Kpz.Profile.WavePointwise

/-!
# Deterministic multiplicities and the translation phase

The linearized spectral error controls a product with arbitrary integer
multiplicities. Negative powers are the rows in the opposite orientation.
The only remaining nonlinear contribution is the sum of the real losses.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation Real

variable {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {D B ρ : ℝ} {x : Fin m → α → Mark d} {c : Fin m → α → ℝ}
  {q Q : Matrix (Fin d) (Fin d) ℂ} (J : JointRows hS q Q κ)

namespace Scales

def weights (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) :=
  fun i j => (r i j:ℝ) * markVariance (x i j)

def amount (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) :=
  ∑ i, ∑ j, weights x r i j

def multiplier (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ × Ω) :=
  ∏ i, ∏ j, (J.F p (x i j).1 (x i j).2)^(r i j)

def predicted (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ × Ω) :=
  ∑ i, ∑ j, -((r i j:ℝ)*J.phase p (x i j))

def totalLoss (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ × Ω) :=
  ∑ i, ∑ j, 3*|(r i j:ℝ)| *J.loss p (x i j)

lemma multiplier_norm (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ × Ω) :
    ‖multiplier J x r p‖ = 1 := by
  simp only [multiplier,norm_prod,norm_zpow,J.unit,_root_.one_zpow,Finset.prod_const_one]

lemma linearize (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ × Ω) :
    ‖multiplier J x r p - Abel.phase (predicted J x r p)‖ ≤ totalLoss J x r p := by
  refine Abel.phase_product _ _ ?_ _ _ fun i => Abel.phase_product _ _ ?_ _ _ ?_
  · intro i
    simp only [norm_prod,norm_zpow,J.unit,_root_.one_zpow,Finset.prod_const_one]
  · intro j
    rw [norm_zpow,J.unit,_root_.one_zpow]
  intro j
  exact Abel.phase_integer (J.unit p _ _) _

lemma raw_imaginary (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) (p : ℝ × Ω) :
    (raw J x (weights x r) p).im =
      predicted J x r p + amount x r * (Abel.phase p.1).im := by
  simp only [raw,amount,predicted,Complex.im_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.im_ofReal_mul,Complex.sub_im,← Complex.ofReal_inv,Complex.im_ofReal_mul,
    Complex.sub_im,Complex.sub_im,Complex.one_im,weights,JointRows.phase]
  have hv := mark_variance_pos S.two_le (x i j)
  field_simp
  ring

lemma angle_difference (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) {p : ℝ × Ω}
    (hp : |p.1| ≤ 1) :
    ‖Abel.phase (predicted J x r p) - Abel.phase (amount x r * p.1)‖ ≤
      ‖raw J x (weights x r) p‖ + |amount x r| * p.1^2 := by
  refine (Abel.phase_lipschitz _ _).trans ?_
  have he : predicted J x r p - amount x r * p.1 = (raw J x (weights x r) p).im -
      amount x r * ((Abel.phase p.1).im + p.1) := by
    rw [raw_imaginary]
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (Complex.abs_im_le_norm _) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Abel.phase_linear hp) (abs_nonneg _)

lemma error_square (x : Fin m → α → Mark d) (r : Fin m → α → ℤ) {p : ℝ × Ω}
    (hp : |p.1| ≤ 1) :
    ‖multiplier J x r p - Abel.phase (amount x r * p.1)‖^2 ≤
      4 * totalLoss J x r p + 4 * ‖raw J x (weights x r) p‖^2 +
      4 * (amount x r*p.1^2)^2 := by
  let a := multiplier J x r p
  let b := Abel.phase (predicted J x r p)
  let c := Abel.phase (amount x r * p.1)
  have hu : ‖a-b‖ ≤ 2 := (norm_sub_le _ _).trans_eq (by
    rw [multiplier_norm,Abel.phase_norm,one_add_one_eq_two])
  have hL : ‖a-b‖^2 ≤ 2*totalLoss J x r p := by
    rw [sq]
    exact mul_le_mul hu (linearize J x r p) (norm_nonneg _) (by norm_num)
  have hR := pow_le_pow_left₀ (norm_nonneg _) (angle_difference J x r hp) 2
  have hT := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a b c) 2
  have h₁ : ‖b-c‖^2 ≤ 2*‖raw J x (weights x r) p‖^2 + 2*(amount x r*p.1^2)^2 := by
    refine hR.trans ?_
    rw [mul_pow,←sq_abs (amount x r)]
    nlinarith only [sq_nonneg (‖raw J x (weights x r) p‖ - |amount x r| *p.1^2)]
  exact hT.trans (by nlinarith only [hL,h₁,sq_nonneg (‖a-b‖ - ‖b-c‖)])

end Scales
end Kpz.Profile.Cut.Contact
