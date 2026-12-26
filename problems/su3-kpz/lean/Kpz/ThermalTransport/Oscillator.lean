import Kpz.ThermalTransport.EnergyEntries

/-!
# The finite-volume oscillator strength sum rule

For the symmetrized spectrum of any matrix, the integral of
2ω tanh(βω/2) is a double commutator in the Gibbs state. Subtracting
the mean changes only the atom at zero, which has no oscillator strength.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H U : Matrix ι ι ℂ} {E : ι → ℝ} {β : ℝ}

omit [Nonempty ι] in
lemma center_double (H X : Matrix ι ι ℂ) (β : ℝ) :
    bracket (centered H β X)ᴴ (bracket H (centered H β X)) =
      bracket Xᴴ (bracket H X) := by
  have he : bracket H (centered H β X) = bracket H X := by
    simp only [bracket,centered,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [he]
  simp only [bracket,centered,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_sub]
  abel

lemma center_time (hH : Hᴴ = H) (X : Matrix ι ι ℂ) (β t : ℝ) :
    let A := centered H β X
    (covariance H X (evo H t X) β + conj (covariance H Xᴴ (evo H t Xᴴ) β))/2 =
      (gibbs H β (Aᴴ * evo H t A) + gibbs H β (evo H t A * Aᴴ))/2 := by
  have ht (Y : Matrix ι ι ℂ) :
      centered H β (evo H t Y) = evo H t (centered H β Y) := by
    rw [centered,centered,gibbs_evo H Y β (.refl H),evo_sub,evo_smul,
      show evo H t 1 = 1 by rw [evo,Matrix.mul_one,expI_mul_neg]]
  have hs : centered H β Xᴴ = (centered H β X)ᴴ := by
    rw [centered,centered,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      Complex.star_def,gibbs_star H X β hH]
  rw [centered_pair _ _ _ _ hH,centered_pair _ _ _ _ hH,ht,ht,hs,
    gibbs_star _ _ _ hH,conjTranspose_mul,evo_conjTranspose hH,
    conjTranspose_conjTranspose]

lemma finite_rule (hH : Hᴴ = H) (X : Matrix ι ι ℂ) (β : ℝ) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      (∀ t, charFun μ t =
        (covariance H X (evo H t X) β + conj (covariance H Xᴴ (evo H t Xᴴ) β))/2) ∧
      Integrable (oscillator β) μ ∧
      ∫ ω, oscillator β ω ∂μ = (gibbs H β (bracket Xᴴ (bracket H X))).re := by
  obtain ⟨U,E,hu,hv,he,hw⟩ := Kpz.ThermalCorrected.exists_eigenbasis hH
  let A := centered H β X
  let W (i : ι) := Real.exp (-(β*E i))
  let D (i j : ι) := E i - E j
  let Z := (Kpz.ThermalState.partition H β).re
  have hz : 0 < Z := partition_pos H β hH
  have hZ : Kpz.ThermalState.partition H β = (Z:ℂ) := by
    apply Complex.ext
    · rfl
    · exact partition_im _ _ hH
  let w (i j : ι) : ℝ := ‖basis U A i j‖^2 * (W j + W i)/(2*Z)
  have hw₀ (i j : ι) : 0 ≤ w i j := by unfold w W; positivity
  let μ := ∑ p : ι × ι, ENNReal.ofReal (w p.1 p.2) • Measure.dirac (D p.1 p.2)
  have hi {V : Type} [NormedAddCommGroup V] (f : ℝ → V) : Integrable f μ := by
    exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have hint {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : ℝ → V) : ∫ x, f x ∂μ = ∑ i, ∑ j, w i j • f (D i j) := by
    rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp (hi f))]
    simp [Fintype.sum_prod_type,integral_dirac,ENNReal.toReal_ofReal (hw₀ ..)]
  refine ⟨μ,?_,fun t => ?_,hi _,?_⟩
  · exact (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp (hi _)
  · rw [charFun_apply_real,hint,center_time hH,gibbs,gibbs,hw β,hZ,
      input_pair hv A _ _ _ (basis_time hu he A t),
      output_pair hv A _ _ _ (basis_time hu he A t)]
    simp only [Finset.sum_div,← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Complex.real_smul,w,D,W]
    push_cast
    ring
  · rw [hint,← center_double H X β,bracket,gibbs,Matrix.mul_sub,trace_sub,hw β,hZ,
      input_pair hv A _ _ _ (basis_bracket hu he A),
      output_pair hv A _ _ _ (basis_bracket hu he A),← Finset.sum_sub_distrib,
      Finset.sum_div,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib,Finset.sum_div,Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    have hw' : (W j + W i) * Real.tanh (β*D i j/2) = W j - W i :=
      population_difference β (E j) (E i)
    simp only [smul_eq_mul,w,oscillator]
    change _ = (((((‖basis U A i j‖^2 : ℝ) : ℂ) * W j * D i j -
      ((‖basis U A i j‖^2 : ℝ) : ℂ) * W i * D i j) / (Z:ℂ))).re
    rw [← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,
      ← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_div,Complex.ofReal_re]
    field_simp
    rw [mul_comm β (D i j)] at hw'
    linear_combination ‖basis U A i j‖^2 * D i j * hw'

end Kpz.ThermalTransport.SumRule
