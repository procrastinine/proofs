import Kpz.ThermalPressure.Energy

/-!
# Estimating a sequence of centred end matrices of varying size
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion

variable {k : ℕ}

def magnitude (i : RowIndex k) (w : ℂ) := width i / (scale i w)^2

lemma magnitude_pos (i : RowIndex k) (w : ℂ) : 0 < magnitude i w :=
  div_pos (width_pos _) (pow_pos (zero_lt_one.trans_le (scale_one _ _)) _)

lemma magnitude_le (i : RowIndex k) (w : ℂ) : magnitude i w ≤ (scale i w)⁻¹ := by
  have hs := zero_lt_one.trans_le (scale_one i w)
  apply (div_le_div_of_nonneg_right (width_scale i w) (sq_nonneg _)).trans_eq
  field_simp

lemma magnitude_square (i : RowIndex k) (w : ℂ) :
    magnitude i w ^ 2 * (scale i w)⁻¹ = width i ^ 2 / scale i w ^ 5 := by
  unfold magnitude
  ring

lemma large (i : RowIndex k) {w : ℂ} {K : ℝ} (hK : 0 < K) (hs : 4*K ≤ scale i w) :
    K * magnitude i w ≤ 1/4 := by
  refine (mul_le_mul_of_nonneg_left (magnitude_le i w) hK.le).trans ?_
  rw [←div_eq_mul_inv,div_le_iff₀ (zero_lt_one.trans_le (scale_one i w))]
  linarith

variable {ι : Type} [Fintype ι] {P : RowIndex k → Curve d}
    {η θ : Bond d} {t : ℝ} {r C : ℝ} {A B : ι → One d} {b : ℂ}
    {T : ∀ i, ι → Mat (P i).Aux}

/-- One centred matrix and its coupling variation, at an arbitrary
point of the affine line. -/
def baseTerm (P : Curve d) (t : ℝ) (w : ℂ) := centred (P.A w + (t:ℂ) • P.B w)
def dirTerm (P : Curve d) (w : ℂ) := centred (P.B w)

def Approximates (P : RowIndex k → Curve d) (A B : ι → One d) (t : ℝ)
    (T : ∀ i, ι → Mat (P i).Aux) (K : ℝ) (i : RowIndex k) (w : ℂ) :=
  Approximation (baseTerm (P i) t w) (dirTerm (P i) w)
    (principal i w (T i) (offset A B t)) (principal i w (T i) B)
    (K * magnitude i w) (scale i w)⁻¹

structure ControlledEnds (P : RowIndex k → Curve d) (A B : ι → One d) (t : ℝ)
    (T : ∀ i, ι → Mat (P i).Aux) : Prop where
  bound : ∃ K L : ℝ, 0 < K ∧ ∀ i w, Jet.Strip.inside w → L ≤ scale i w →
    Approximates P A B t T K i w

structure ExpansionAlong (Z : ℝ → Family k) (J : ℝ → ℂ) (t : ℝ) : Prop where
  value : ∃ K L : ℝ, 0 ≤ K ∧ ∀ i w, Jet.Strip.inside w → L ≤ scale i w →
    ‖Z t i w - 1 - J t * leading i w‖ ≤ K * width i^2 / scale i w^5
  first : ∃ K L : ℝ, 0 ≤ K ∧ ∀ i w, Jet.Strip.inside w → L ≤ scale i w →
    ‖Fusion.first Z t i w - deriv J t * leading i w‖ ≤ K * width i^2 / scale i w^5
  second : ∃ K L : ℝ, 0 ≤ K ∧ ∀ i w, Jet.Strip.inside w → L ≤ scale i w →
    ‖Fusion.second Z t i w - deriv (deriv J) t * leading i w‖ ≤ K * width i^2 / scale i w^5

lemma quadratic_small {i : RowIndex k} {w : ℂ} {K : ℝ}
    (h : Disk η θ r C) (hk : 0 < K) (hs : 16*C*K ≤ scale i w) :
    8*C*(K*magnitude i w)^2 ≤ 1/2 := by
  have hc := h.cost
  have hx := zero_lt_one.trans_le (scale_one i w)
  have ha : 8*C*(K*magnitude i w) ≤ 1/2 := by
    rw [←mul_assoc]
    refine (mul_le_mul_of_nonneg_left (magnitude_le i w) (by positivity)).trans ?_
    rw [←div_eq_mul_inv,div_le_iff₀ hx]
    linarith
  have hp := magnitude_pos i w
  have hb : K*magnitude i w ≤ 1 := by nlinarith
  rw [sq,←mul_assoc]
  exact (mul_le_of_le_one_right (by positivity) hb).trans ha

end Kpz.ThermalPressure
