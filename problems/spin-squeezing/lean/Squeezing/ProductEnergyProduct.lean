module

public import Squeezing.ProductEnergyFluctuation
public import Squeezing.ProductEnergyLower

@[expose] public section

/-!
# Logarithmic comparison for an actual ordered product

At the stationary polarization, completing the square expresses the
field logarithm minus the reference Gibbs logarithm as three centered
spin squares divided by the volume, and a scalar normalization. The
finite mesh accounts for the extra factor √N in that normalization.
All constants below are independent of the system size.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators HybridCasimir HybridGibbs Conjecture Mixed Ward
open GraphEnergy.MeanField Layer.Thermal Velocity GibbsSymmetry GraphCost

variable {N : ℕ} {β J a u v m c : ℝ}

def fluctuationOp (N : ℕ) (m : ℝ) := deviationX N (2*m)^2 + jy N^2 + jz N^2

theorem fluctuation_eq (N : ℕ) (m : ℝ) :
    fluctuationOp N m = casimir N - ((2*N*m:ℝ):ℂ) • jx N +
      (((N*m)^2:ℝ):ℂ) • (1:Op N) := by
  rw [fluctuationOp,deviationX,show (N:ℝ)*(2*m)/2=N*m by ring,
    sq,sub_mul,mul_sub,mul_sub,casimir,←jy,←sq]
  simp only [mul_scalar,scalar_mul,mul_one,one_mul]
  push_cast
  module

theorem fluctuation_rms (hN : 0 < N) (ho : Ordered u m) :
    rms (state N (Real.tanh (u*m)) 0) (fluctuationOp N m) ≤ 3*N := by
  have hd := (product_frame N (u*m)).positive
  obtain ⟨hx,hy,hz⟩ := principal_rms hN (u*m)
  rw [ho.stationary] at hx hy hz hd
  rw [ho.stationary,fluctuationOp]
  apply (prepared_add hd).trans
  apply le_trans (add_le_add ((prepared_add hd).trans (add_le_add hx hy)) hz)
  exact le_of_eq (by ring)

theorem scaled_reference (N : ℕ) (β J a : ℝ) :
    (-β:ℂ) • reference N J a =
      ((β*J/2/N:ℝ):ℂ) • casimir N - ((β*a/2/N:ℝ):ℂ) • jz N^2 := by
  rw [reference,exchange,ideal,smul_add,smul_smul,smul_smul]
  push_cast
  module

theorem complete_square (hN : 0 < N) (u m : ℝ) :
    ((u/N:ℝ):ℂ) • fluctuationOp N m =
      ((u/N:ℝ):ℂ) • casimir N - ((2*(u*m):ℝ):ℂ) • jx N +
      ((N*u*m^2:ℝ):ℂ) • (1:Op N) := by
  rw [fluctuation_eq,smul_add,smul_sub,smul_smul,smul_smul,
    ←Complex.ofReal_mul,←Complex.ofReal_mul,
    show u/(N:ℝ)*(2*N*m) = 2*(u*m) by field_simp,
    show u/(N:ℝ)*(N*m)^2 = N*u*m^2 by field_simp]

def shiftValue (N : ℕ) (β J a m : ℝ) :=
  logZ (reference N J a) β - N*pressure (β*J/2) m - Real.log (steps N)

theorem single_identity (hN : 0 < N) (β J a m : ℝ) :
    spinLog N (β*J/2*m) - gibbsLog (reference N J a) β -
      (Real.log (steps N):ℂ) • (1:Op N) =
    ((β*a/2/N:ℝ):ℂ) • jz N^2 - ((β*J/2/N:ℝ):ℂ) • fluctuationOp N m +
      (shiftValue N β J a m:ℂ) • (1:Op N) := by
  rw [spinLog,gibbsLog,scaled_reference,complete_square hN,shiftValue,pressure]
  push_cast
  module

def normalizationBound (u v m c : ℝ) :=
  max (Real.log (lowerFactor u v m)) (Real.log (upperFactor u v c))

theorem shift_bound (hN : 0 < N) (ho : Ordered (β*J/2) m) (hv : 0 < β*a/2)
    (hc : 0 < c) (hd : Drop (β*J/2) m c) :
    |shiftValue N β J a m| ≤ normalizationBound (β*J/2) (β*a/2) m c := by
  rw [shiftValue,normalizationBound,abs_le]
  have hL := le_max_left (Real.log (lowerFactor (β*J/2) (β*a/2) m))
    (Real.log (upperFactor (β*J/2) (β*a/2) c))
  have hR := le_max_right (Real.log (lowerFactor (β*J/2) (β*a/2) m))
    (Real.log (upperFactor (β*J/2) (β*a/2) c))
  exact ⟨by linarith only [reference_lower hN ho.positive ho.radius hv.le,hL],
    by linarith only [reference_upper hN ho.positive hv hc hd,hR]⟩

def singleBound (u v m c : ℝ) := v + 3*u + normalizationBound u v m c

theorem single_log (hN : 0 < N) (ho : Ordered (β*J/2) m) (hv : 0 < β*a/2)
    (hc : 0 < c) (hd : Drop (β*J/2) m c) :
    rms (state N (Real.tanh (β*J/2*m)) 0)
      (spinLog N (β*J/2*m) - gibbsLog (reference N J a) β -
        (Real.log (steps N):ℂ) • (1:Op N)) ≤ singleBound (β*J/2) (β*a/2) m c := by
  let d := product_frame N (β*J/2*m)
  have hu := ho.positive
  have hz := (principal_rms hN (β*J/2*m)).2.2
  have ht := fluctuation_rms hN ho
  rw [single_identity hN,singleBound]
  apply (prepared_add d.positive).trans
  refine add_le_add ((prepared_sub d.positive).trans ?_) ?_
  · rw [prepared_smul d.positive,prepared_smul d.positive,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity),abs_of_pos (by positivity)]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hz (by positivity))
      (mul_le_mul_of_nonneg_left ht (by positivity)))
    exact le_of_eq (by field_simp)
  rw [prepared_smul d.positive,prepared_one d.trace,Complex.norm_real,Real.norm_eq_abs,mul_one]
  exact shift_bound hN ho hv hc hd

def productBound (u v m c : ℝ) := orbitBound (overlapBound (u*m)) (singleBound u v m c)

theorem product_log (hN : 0 < N) (ho : Ordered (β*J/2) m) (hv : 0 < β*a/2)
    (hc : 0 < c) (hd : Drop (β*J/2) m c) :
    ∃ R, Nonempty (Frame (probes N (β*J/2*m)) R) ∧
      D₂ (probes N (β*J/2*m)) R (gibbsLog (reference N J a) β) ≤
        productBound (β*J/2) (β*a/2) m c := by
  have hz := (rotational N J).z.add_left (ideal_charge N a)
  refine probe_log hN (mul_pos ho.positive ho.radius) ?_ (single_log hN ho hv hc hd)
  exact ((HybridQuench.commute_scalar hz _).sub_left
    (HybridQuench.commute_scalar (Commute.one_left _) _)).symm

end Squeezing.ProductEnergy
