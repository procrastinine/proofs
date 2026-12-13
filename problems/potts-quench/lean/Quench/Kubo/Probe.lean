module

public import Quench.Kubo.Release
public import Quench.Potts.Columns.Signal

/-!
# The equilibrium harmonic of the cosine probe

At zero real time the source insertion is a spatial cosine sum of
the marked heat traces. Consequently each temporal cosine harmonic
agrees with a real part of the complex Fourier transform.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)

open Real

variable [NeZero n]

omit [Nonempty C] in
theorem observe_zero (f : C → ℝ) (M : Matrix X X ℝ) :
    observe f 0 M = trace (Twist.site 0 f * M) := by
  simp only [observe_apply,unitary,neg_zero,Complex.ofReal_zero,mul_zero,
    zero_smul,NormedSpace.exp_zero,Matrix.mul_one]
  change (trace ((Twist.site 0 f).map Complex.ofRealHom * M.map Complex.ofRealHom)).re = _
  rw [← Matrix.map_mul]
  have h (A : Matrix X X ℝ) : (trace (A.map Complex.ofRealHom)).re = trace A := by
    simp [trace]
  exact h _

theorem pair_zero (β p : ℝ) (f : C → ℝ) (s : ℝ) :
    pair β p 0 f n s = ∑ j : Fin n, cos (p * j.val) *
      Spatial.read (bulkEnergy C) (β*s) (β*(1-s)) f f j.val n := by
  rw [pair,observe_zero,source,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Spatial.read_eq,show β*s+β*(1-s)=β by ring,Spatial.ring,Spatial.marked,
    Matrix.mul_smul,Matrix.smul_mul, Matrix.mul_smul,trace_smul,smul_eq_mul,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_div_assoc]
  rfl

theorem harmonic_re (m : ℕ) (s : ℝ) :
    (harmonic m s).re = cos ((2*π*m)*s) := by
  have h : harmonic m s = Complex.exp (↑(-((2*π*m)*s) : ℝ) * Complex.I) := by
    rw [harmonic]
    push_cast
    ring_nf
  rw [h,Complex.exp_ofReal_mul_I_re,cos_neg]

omit [Nonempty C] [NeZero n] in
theorem mode_re (e β : ℝ) (f : C → ℝ) (m j n : ℕ) :
    (Spatial.timeMode e β f m j n).re = ∫ s in (0:ℝ)..1, cos ((2*π*m)*s) *
      Spatial.read e (β*s) (β*(1-s)) f f j n := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (Spatial.mode_integrable e β f m j n)
  simpa only [Spatial.timeMode,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,harmonic_re] using h.symm

theorem pair_harmonic (β p : ℝ) (f : C → ℝ) (m : ℕ) :
    (∫ s in (0:ℝ)..1, cos ((2*π*m)*s) * pair β p 0 f n s) =
      ∑ j : Fin n, cos (p*j.val) * (Spatial.timeMode (bulkEnergy C) β f m j.val n).re := by
  simp only [pair_zero,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [mode_re,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ => mul_left_comm _ _ _
  intro j _
  exact (Continuous.mul (by fun_prop)
    (continuous_const.mul (Spatial.read_continuous _ _ _ _ _ _))).intervalIntegrable 0 1

end Quench.Potts.Kubo
end
