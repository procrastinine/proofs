import Kpz.Profile.WavePhaseMatrix
import Kpz.Profile.WavePhaseBeta
import Kpz.Inputs.EndSym
import Kpz.Mixture.PrincipalSpin

/-!
# Distribution of the overlap with a fixed line

The symmetric-power resolution of the identity computes every power
moment of the overlap. The rank of the symmetric tensor space gives
the binomial coefficient in these moments and hence a dimension-dependent
bound at small overlap. At a single point the square of the inverse
square root fails to be integrable.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax Filter
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

open Scatter Kpz.CurrentBound Kpz.Rows.Gate

variable {d : ℕ} [NeZero d]

variable {P Q : Plane (Fin d)}

lemma symmetric_overlap (n : ℕ) (hP : P ∈ orbit (firstLine d)) (hQ : Q ∈ orbit (firstLine d)) :
    trace (rhoA (s := n) P.val * rhoA Q.val) = (overlap P Q : ℂ)^n := by
  have hh : rhoA (s := n) P.val * rhoA P.val = rhoA P.val := by
    rw [rhoA_mul, show P.val * P.val = P.val from P.property.isIdempotentElem]
  calc
    _ = trace (rhoA (s := n) P.val * rhoA Q.val * rhoA P.val) := by
      rw [trace_mul_comm (_ * _) _,← Matrix.mul_assoc,hh]
    _ = trace (rhoA (s := n) ((overlap P Q:ℂ) • P.val)) := by
      rw [rhoA_mul,rhoA_mul,line_compression hP,overlap_eq hP hQ]
    _ = trace ((overlap P Q:ℂ)^n • rhoA (s := n) P.val) := by
      rw [rhoA,Mixture.tp_smul,Matrix.mul_smul,Matrix.smul_mul,rhoA]
    _ = _ := by rw [trace_smul,symmetric_trace n P hP,smul_eq_mul,mul_one]

omit [NeZero d] in
lemma overlap_continuous (Q : Plane (Fin d)) : Continuous fun P => overlap P Q :=
  Complex.continuous_re.comp ((continuous_subtype_val.matrix_mul
    (continuous_const (y := Q.val))).matrix_trace)

lemma overlap_interval (hQ : Q ∈ orbit (firstLine d)) :
    ∀ᵐ P ∂orbitLaw (firstLine d), overlap P Q ∈ Set.Icc (0:ℝ) 1 := by
  filter_upwards [orbitLaw_supported (firstLine d)] with P hP
  exact ⟨overlap_nonneg hP hQ,overlap_le_one hP hQ⟩

theorem overlap_moment (hd : 2 ≤ d) (hQ : Q ∈ orbit (firstLine d)) (n : ℕ) :
    (∫ P, overlap P Q ^ n ∂orbitLaw (firstLine d)) = ((n+(d-1)).choose (d-1) : ℝ)⁻¹ := by
  let C := symmetricFrame n hd
  have he := C.resolve (rhoA Q.val)
  have hi := Coherent.integrable_cont (ν := orbitLaw (firstLine d)) (C.cont_symbol (rhoA Q.val))
  have hr := integral_re hi
  simp only [RCLike.re_to_complex] at hr
  rw [he,tauA_re,symmetric_trace n Q hQ,Complex.one_re,Inputs.symIdx_card hd n,
    show n+d-1 = n+(d-1) by omega,one_div] at hr
  refine (integral_congr_ae ?_).trans hr
  filter_upwards [orbitLaw_supported (firstLine d)] with P hP
  unfold C
  rw [symmetricFrame_proj n hd hP,symmetric_overlap n hP hQ,← Complex.ofReal_pow,
    Complex.ofReal_re]

theorem overlap_complement (hd : 2 ≤ d) (hQ : Q ∈ orbit (firstLine d)) (n : ℕ) :
    (∫ P, (1-overlap P Q)^n ∂orbitLaw (firstLine d)) =
      (((d-2:ℕ):ℝ)+1)/(((d-2:ℕ):ℝ)+n+1) := by
  apply complementary_moments (overlap_continuous Q).measurable (overlap_interval hQ) _ n
  rw [show d-2+1 = d-1 by omega]
  exact overlap_moment hd hQ

theorem line_overlap_positive (hd : 2 ≤ d) (hQ : Q ∈ orbit (firstLine d)) :
    ∀ᵐ P ∂orbitLaw (firstLine d), 0 < overlap P Q :=
  overlap_ae_positive (overlap_continuous Q).measurable (overlap_interval hQ)
    (overlap_complement hd hQ)

theorem line_overlap_small (hd : 2 ≤ d) (hQ : Q ∈ orbit (firstLine d))
    {r : ℝ} (hr : 0 < r) :
    (orbitLaw (firstLine d)).real {P | overlap P Q ≤ r} ≤ 4 * ((d:ℝ)-1) * r := by
  have hh := overlap_small_ball (overlap_continuous Q).measurable (overlap_interval hQ)
    (overlap_complement hd hQ) hr
  rwa [Nat.cast_sub hd,Nat.cast_ofNat,show (d:ℝ)-2+1 = d-1 by ring] at hh

theorem line_cost_tail (hd : 2 ≤ d) (hQ : Q ∈ orbit (firstLine d))
    {u : ℝ} (hu : 0 < u) :
    (orbitLaw (firstLine d)).real {P | u ≤ cost (overlap P Q)} ≤
      4 * ((d:ℝ)-1) * u⁻¹^2 := by
  refine (measureReal_mono ?_).trans (line_overlap_small hd hQ (by positivity))
  intro P hP
  change u ≤ (√(overlap P Q))⁻¹ at hP
  have hpos : 0 < √(overlap P Q) := inv_pos.mp (hu.trans_le hP)
  have he := inv_anti₀ hu hP
  rw [inv_inv] at he
  change overlap P Q ≤ u⁻¹^2
  simpa only [Real.sq_sqrt (Real.sqrt_pos.mp hpos).le] using pow_le_pow_left₀ hpos.le he 2

theorem line_cost_square_diverges (hd : 2 ≤ d) (hQ : Q ∈ orbit (firstLine d)) :
    ¬ Integrable (fun P => cost (overlap P Q)^2) (orbitLaw (firstLine d)) := by
  intro hi
  apply overlap_inverse_diverges (overlap_continuous Q).measurable (overlap_interval hQ)
    (overlap_complement hd hQ)
  refine hi.congr ?_
  filter_upwards [overlap_interval hQ] with P hP
  rw [cost,inv_pow,Real.sq_sqrt hP.1]

end Kpz.Profile.PhaseWord
