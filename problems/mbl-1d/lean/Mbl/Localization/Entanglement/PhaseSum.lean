module

public import Mbl.Localization.Entanglement.TorusMoment
public import Mbl.Localization.Entanglement.Dilation

/-!
# Independent uniform phases multiplying rectangular matrices

Changing a single phase differentiates just one summand. The first
derivative multiplies that summand by i, and the second derivative
negates it. Dilation then turns a rectangular sum into a Hermitian
process with the original matrix variance bounds.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset MeasureTheory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology ComplexConjugate

namespace Moment

variable {I L R : Type*}

/-- Character of one phase coordinate. -/
def scalar (x : UnitAddTorus I) (i : I) : ℂ := phaseValue (x i)

lemma scalar_continuous (i : I) : Continuous (fun x : UnitAddTorus I => scalar x i) :=
  phaseValue_continuous.comp (continuous_apply _)

lemma scalar_norm (x : UnitAddTorus I) (i : I) : ‖scalar x i‖ = 1 :=
  norm_phaseValue (x i)

lemma scalar_energy (E : I → ℝ) (t : ℝ) (i : I) :
    scalar (phases E t) i = phase (-(E i)) t :=
  phaseValue_phases E t i

variable [DecidableEq I]

lemma scalar_turn (x : UnitAddTorus I) (j : I) (t : ℝ) :
    scalar (turn j x t) j = scalar x j * Complex.exp ((t : ℂ) * Complex.I) := by
  simp only [scalar, turn, Pi.add_apply, Pi.single_eq_same, phaseValue_add]
  congr 1
  rw [phaseValue_coe]
  congr 1
  push_cast
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

lemma scalar_deriv (x : UnitAddTorus I) (j : I) :
    HasDerivAt (fun t => scalar (turn j x t) j) (Complex.I * scalar x j) 0 := by
  simp_rw [scalar_turn]
  have hd := (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (scalar x j)
  simpa [mul_comm] using hd

variable [Fintype I] [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- A rectangular matrix series with unit complex phases. -/
def series (X : I → Matrix L R ℂ) (x : UnitAddTorus I) := ∑ i, scalar x i • X i

omit [DecidableEq I] [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R] in
lemma series_continuous (X : I → Matrix L R ℂ) : Continuous (series X) :=
  continuous_finsetSum _ fun i _ => (scalar_continuous i).smul continuous_const

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
lemma series_turn (X : I → Matrix L R ℂ) (x : UnitAddTorus I) (j : I) (t : ℝ) :
    series X (turn j x t) =
      scalar (turn j x t) j • X j + ∑ i ∈ univ.erase j, scalar x i • X i := by
  rw [series, ← add_sum_erase _ _ (mem_univ j)]
  congr 1
  exact sum_congr rfl fun i hi => by
    simp [scalar, turn, Pi.single_eq_of_ne (mem_erase.mp hi).1]

omit [DecidableEq L] in
lemma series_deriv (X : I → Matrix L R ℂ) (x : UnitAddTorus I) (j : I) :
    HasDerivAt (fun t => series X (turn j x t))
      ((Complex.I * scalar x j) • X j) 0 := by
  simp_rw [series_turn]
  exact ((scalar_deriv x j).smul_const (X j)).add_const _

omit [Fintype I] [DecidableEq L] in
lemma series_second (X : I → Matrix L R ℂ) (x : UnitAddTorus I) (j : I) :
    HasDerivAt (fun t => (Complex.I * scalar (turn j x t) j) • X j)
      (-(scalar x j • X j)) 0 := by
  have hd := ((scalar_deriv x j).const_mul Complex.I).smul_const (X j)
  simpa only [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul] using hd

/-- Hermitian process associated with any finite independent phase series. -/
def phaseProcess (X : I → Matrix L R ℂ) {V : ℝ}
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ)) : Process I (L ⊕ R) V where
  H x := dilation (series X x)
  B j x := dilation ((Complex.I * scalar x j) • X j)
  C j x := dilation (-(scalar x j • X j))
  continuous := dilation.continuous.comp (series_continuous X)
  first_continuous j := dilation.continuous.comp
    ((continuous_const.mul (scalar_continuous j)).smul continuous_const)
  second_continuous j := dilation.continuous.comp
    (((scalar_continuous j).smul continuous_const).neg)
  hermitian _ := dilation_hermitian _
  first_hermitian _ _ := dilation_hermitian _
  first j x := dilation.hasFDerivAt.comp_hasDerivAt _ (series_deriv X x j)
  second j x := dilation.hasFDerivAt.comp_hasDerivAt _ (series_second X x j)
  laplacian x := by rw [← map_sum, Finset.sum_neg_distrib, map_neg]; rfl
  variance x := dilation_variance X hl hr (fun j => Complex.I * scalar x j)
    (fun j => by rw [norm_mul, Complex.norm_I, scalar_norm, mul_one])

/-- Uniform independent phases, arbitrary rectangular matrices and all integer
moments. The prefactor is the sum of the two dimensions. -/
theorem phase_moment [Nonempty R] (X : I → Matrix L R ℂ) {V : ℝ} (hv : 0 ≤ V)
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ)) (q : ℕ) :
    (∫ x, ‖series X x‖^(2*q) ∂haar I) ≤
      ((Fintype.card L : ℝ) + Fintype.card R) * (2*(q:ℝ)*V)^q := by
  let P := phaseProcess X hl hr
  have hu := P.op_bound hv q
  rw [Fintype.card_sum, Nat.cast_add] at hu
  refine le_trans ?_ hu
  exact integral_mono (((series_continuous X).norm.pow _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) ((P.continuous.norm.pow _).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) fun x =>
      pow_le_pow_left₀ (norm_nonneg _) (dilation_norm (series X x)) _

end Moment

end Mbl.Localization.Entanglement
