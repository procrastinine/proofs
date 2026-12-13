module

public import Squeezing.AxialProfile
public import Squeezing.GraphEnergyRadialDifference
public import Squeezing.GraphEnergyRadialMeasured

@[expose] public section

/-!
# The joint measurement of spin length and axial charge
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open WeightedTorque (bound_single bounds_pair prefactor logZ_bounds mismatch_thermal)
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open RotationSpectrum (Magnet)
open Gaussian (system tailCost)

open Gaussian (charge step level)
open GraphSpin (P_hermitian P_idem P_commute P_sum P_level P_casimir)

/-- The contribution of spins with Casimir at most Nx to the charge variance per site. -/
def shortMoment (ρ : Op N) (x : ℝ) :=
  ∑ l : Fin (N+1), if GraphSpin.value N l.val / N ≤ x then
    Mixed.mean ρ (GraphSpin.P N l.val * component Z (uniform N)) else 0

def weight (f : (system J Jz P).Frame) (β : ℝ) (i : f.ι) (l : Fin (N+1)) :=
  f.prob β i * ‖GraphSpin.P N l.val (f.B i)‖^2

theorem weight_nn (f : (system J Jz P).Frame) (β : ℝ) (i : f.ι) (l : Fin (N+1)) :
    0 ≤ weight f β i l := mul_nonneg (f.prob_pos _ _).le (sq_nonneg _)

theorem projection_mass (w : Space N) (l : ℕ) :
    expval (GraphSpin.P N l) w = ‖GraphSpin.P N l w‖^2 := by
  have hh : star (GraphSpin.P N l) = GraphSpin.P N l :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (P_hermitian N l)
  exact (congrArg (fun T : Op N => expval T w) (P_idem N l).symm).trans (square_form hh _)

theorem resolution (w : Space N) :
    ∑ l : Fin (N+1), ‖GraphSpin.P N l.val w‖^2 = ‖w‖^2 := by
  simp only [←projection_mass,←eval_sum]
  rw [Fin.sum_univ_eq_sum_range (GraphSpin.P N),P_sum,eval_one]

theorem weight_row (f : (system J Jz P).Frame) (β : ℝ) (i : f.ι) :
    ∑ l, weight f β i l = f.prob β i := by
  simp only [weight,←Finset.mul_sum,resolution,f.B.norm_eq_one,one_pow,mul_one]

theorem weight_total (f : (system J Jz P).Frame) (β : ℝ) :
    ∑ i, ∑ l, weight f β i l = 1 := by simp only [weight_row,f.prob_sum]

theorem spin_probability (f : (system J Jz P).Frame) (β : ℝ) (l : Fin (N+1)) :
    ∑ i, weight f β i l = gibbs (xxz 0 J Jz P) (GraphSpin.P N l.val) β := by
  rw [show xxz 0 J Jz P = (system J Jz P).H from rfl,f.weighted]
  simp only [weight,projection_mass]

theorem spin_charge (f : (system J Jz P).Frame) (β : ℝ) (l : Fin (N+1)) :
    ∑ i, weight f β i l * charge f i^2 =
      Mixed.mean (base (xxz 0 J Jz P) β) (GraphSpin.P N l.val * component Z (uniform N)) := by
  rw [base_mean (ferro_symm _ _ _),show xxz 0 J Jz P = (system J Jz P).H from rfl,f.weighted]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : expval (GraphSpin.P N l.val * component Z (uniform N)) (f.B i) =
      charge f i^2 * expval (GraphSpin.P N l.val) (f.B i) := by
    rw [expval,mul_apply_eq_comp,charge_square f,map_smul,inner_smul_right,
      Complex.re_ofReal_mul]
    rfl
  rw [he,projection_mass,weight]
  ring

theorem shortMoment_eq (f : (system J Jz P).Frame) (β x : ℝ) :
    shortMoment (base (xxz 0 J Jz P) β) x =
      ∑ l : Fin (N+1), if GraphSpin.value N l.val / N ≤ x
        then ∑ i, weight f β i l * charge f i^2 else 0 := by
  simp only [shortMoment,spin_charge]

/-- The same variance on a band separated from zero charge. -/
def shortBand (f : (system J Jz P).Frame) (β x : ℝ) :=
  ∑ l : Fin (N+1), if GraphSpin.value N l.val / N ≤ x then
    ∑ i, if 1 / 64 < charge f i ^ 2 then weight f β i l * charge f i ^ 2 else 0 else 0

def cutoff (q : ℝ) := max 0 (min 1 (16*|q|-1))

def band (N : ℕ) := Axial.profile N (fun a => cutoff (step N * a))

def shortProj (N : ℕ) (x : ℝ) :=
  ∑ l : Fin (N+1), if GraphSpin.value N l.val / N ≤ x then GraphSpin.P N l.val else 0

theorem cutoff_one {q : ℝ} (h : 1 / 64 < q^2) : cutoff q = 1 := by
  have he : 1 ≤ 16*|q|-1 := by nlinarith [abs_nonneg q,sq_abs q]
  rw [cutoff,min_eq_left he,max_eq_right zero_le_one]

theorem band_eigen (f : (system J Jz P).Frame) (i : f.ι) :
    band N (f.B i) = (cutoff (charge f i):ℂ) • f.B i :=
  Axial.profile_eigen _ (f.hq i)

theorem shortBand_le (f : (system J Jz P).Frame) (β x : ℝ) :
    shortBand f β x ≤ Mixed.mean (base (xxz 0 J Jz P) β)
      (shortProj N x * (band N ^ 2 * component Z (uniform N))) := by
  rw [base_mean (ferro_symm _ _ _),show xxz 0 J Jz P = (system J Jz P).H from rfl,
    f.weighted,shortProj,Finset.sum_mul,shortBand]
  simp only [eval_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i : f.ι => fun l : Fin (N+1) => _)]
  refine Finset.sum_le_sum fun l _ => ?_
  split_ifs with hl
  · refine Finset.sum_le_sum fun i _ => ?_
    have he : expval (GraphSpin.P N l.val * (band N ^ 2 * component Z (uniform N))) (f.B i) =
        charge f i^2 * cutoff (charge f i)^2 * expval (GraphSpin.P N l.val) (f.B i) := by
      rw [expval,mul_apply_eq_comp,mul_apply_eq_comp,charge_square f,map_smul,sq (band N),
        mul_apply_eq_comp]
      simp only [band_eigen f,map_smul,inner_smul_right,Complex.re_ofReal_mul,expval]
      ring
    rw [he,projection_mass]
    split_ifs with hq
    · rw [cutoff_one hq,weight]
      exact le_of_eq (by ring)
    · have hp := f.prob_pos β i
      positivity
  · simp [expval]


end Squeezing.GraphEnergy.Radial
