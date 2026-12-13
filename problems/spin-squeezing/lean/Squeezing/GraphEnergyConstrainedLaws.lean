module

public import Squeezing.ChargeLimitDiagonal
public import Squeezing.GraphEnergyGaussianBalancePacketSector
public import Squeezing.GraphCostPure

@[expose] public section

/-!
# The Gibbs weights at a prescribed binomial charge distribution
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}


/-- Every self-adjoint charge-conserving Hamiltonian supplies a joint
energy and charge basis. No further symmetry is imposed. -/
def magnet (H : Op N) (hh : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) : Magnet N :=
  ⟨H,jz N,0,hh,GraphCost.axial_symmetric N,hc,by simp⟩

def mass (N : ℕ) (q : ℝ) := avg N (fun y => if y=q then 1 else 0)

def blockZ (f : w.Frame) (β q : ℝ) :=
  ∑ i, if f.charge i=q then Real.exp (-β*f.E i) else 0

def potential (f : w.Frame) (β q : ℝ) :=
  Real.log (mass N q) - Real.log (blockZ f β q)

def energy (f : w.Frame) (β : ℝ) (i : f.ι) := -β*f.E i + potential f β (f.charge i)

def weight (f : w.Frame) (β : ℝ) (i : f.ι) := Real.exp (energy f β i)

def pressure (f : w.Frame) (β : ℝ) := -avg N (potential f β)

def FixedCharge (σ : Op N) :=
  ∀ g : ℝ → ℝ, mean σ (Axial.profile N g) = avg N g

theorem product_charge (N : ℕ) (p : ℝ) : FixedCharge (Mixed.state N p 0) :=
  fun g => ChargeLimit.mean_profile N g p

theorem FixedCharge.projection (h : FixedCharge σ) (j : ℕ) :
    mean σ (Gaussian.Balance.Packet.C N j) = mass N (Gaussian.Balance.site N j) := h _

variable (f : w.Frame) (hq : w.Q = jz N)
include hq

theorem level (g : ℝ → ℝ) (i : f.ι) :
    Axial.profile N g (f.B i) = (g (f.charge i):ℂ) • f.B i :=
  Axial.profile_eigen g (by rw [←hq]; exact f.hq i)

theorem charge_law (g : ℝ → ℝ) :
    (∑ i, g (f.charge i))/(2:ℝ)^N = avg N g := by
  have ha : (basisTrace (Axial.profile N g)).re = ∑ i, g (f.charge i) := by
    rw [Ward.trace_basis _ f.B,Complex.re_sum]
    exact sum_congr rfl fun i _ => level_expval _ _ _ (f.B.norm_eq_one i) (level f hq g i)
  obtain ⟨b,hb⟩ := ThermalTail.ket_basis N
  rw [←ha,Ward.trace_basis _ b,Complex.re_sum]
  change (∑ i, expval (Axial.profile N g) (b i))/(2:ℝ)^N = _
  simp only [hb,ChargeLimit.flat_level,sum_const,card_univ,nsmul_eq_mul]
  simp [Exchange.Config]

theorem mass_pos (i : f.ι) : 0 < mass N (f.charge i) := by
  rw [mass,←charge_law f hq]
  exact div_pos (sum_pos' (fun j _ => by split <;> norm_num) ⟨i,mem_univ _,by simp⟩)
    (by positivity)

omit hq in
theorem blockZ_pos (β : ℝ) (i : f.ι) : 0 < blockZ f β (f.charge i) := by
  apply sum_pos' (fun _ _ => by split <;> positivity)
  exact ⟨i,mem_univ _,by simp [Real.exp_pos]⟩

theorem potential_exp (β : ℝ) (i : f.ι) :
    Real.exp (potential f β (f.charge i)) =
      mass N (f.charge i)/blockZ f β (f.charge i) := by
  rw [potential,Real.exp_sub,Real.exp_log (mass_pos f hq i),
    Real.exp_log (blockZ_pos f β i)]

theorem weight_eq (β : ℝ) (i : f.ι) :
    weight f β i = Real.exp (-β*f.E i)*mass N (f.charge i)/blockZ f β (f.charge i) := by
  rw [weight,energy,Real.exp_add,potential_exp f hq,←mul_div_assoc]

theorem weighted (β : ℝ) (g : ℝ → ℝ) :
    ∑ i, weight f β i*g (f.charge i) = avg N g := by
  let A (i : f.ι) (q : ℝ) := if f.charge i=q then Real.exp (-β*f.E i) else 0
  have hh (i : f.ι) :
      weight f β i*g (f.charge i) =
        (∑ j, A i (f.charge j)*g (f.charge j)/blockZ f β (f.charge j))/(2:ℝ)^N := by
    rw [weight_eq f hq,mass,←charge_law f hq]
    have he (j : f.ι) : A i (f.charge j)*g (f.charge j)/blockZ f β (f.charge j) =
        (if f.charge j = f.charge i then (1:ℝ) else 0) *
          (Real.exp (-β*f.E i)*g (f.charge i)/blockZ f β (f.charge i)) := by
      by_cases hj : f.charge j=f.charge i
      · simp [A,hj]
      simp [A,hj,Ne.symm hj]
    simp only [he,←sum_mul]
    ring
  simp_rw [hh]
  rw [←sum_div,sum_comm,←charge_law f hq]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_div,←sum_mul]
  change blockZ f β (f.charge i)*g (f.charge i)/blockZ f β (f.charge i) = _
  exact mul_div_cancel_left₀ _ (blockZ_pos f β i).ne'

theorem weight_sum (β : ℝ) : ∑ i, weight f β i = 1 := by
  simpa only [mul_one,ChargeLimit.avg_const] using weighted f hq β (fun _ => 1)

end Squeezing.GraphEnergy.Constrained
