module

public import Squeezing.GraphEnergyRadialShortUniform

@[expose] public section

/-!
# Domination of every nonnegative measured spin and charge statistic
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

open Gaussian (step_pos)
variable {C K τ W R : ℝ}

/-- A test of the measured pair (Casimir/N, charge/√N). -/
def statistic (f : (system J Jz P).Frame) (β : ℝ) (g : ℝ → ℝ → ℝ) :=
  ∑ l : Fin (N+1), ∑ i, weight f β i l * g (GraphSpin.value N l.val / N) (charge f i)

theorem statistic_nonneg (f : (system J Jz P).Frame) (β : ℝ) {g : ℝ → ℝ → ℝ}
    (hg : ∀ x q, 0 ≤ g x q) : 0 ≤ statistic f β g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _ _ _) (hg _ _)

theorem uniform_level (f : (system J Jz (uniform N)).Frame) (l : ℕ) (i : f.ι)
    (h : GraphSpin.P N l (f.B i) ≠ 0) :
    -2*f.E i = uniformScore N l J Jz (charge f i) := by
  have he := test_uniform f l (fun _ => 1) i
  rw [coupling_eq,smul_apply,f.hE,map_smul,map_smul,test_apply f,
    Complex.ofReal_one,one_smul,smul_smul] at he
  apply Complex.ofReal_injective
  push_cast
  exact smul_left_injective ℂ h he

theorem uniform_trace (f : (system J Jz (uniform N)).Frame) (l : Fin (N+1)) (a : ℝ → ℝ)
    (β : ℝ) :
    Real.exp (-(β*(2*J+Jz)/4)) * (f.partition β * ∑ i, weight f β i l * a (charge f i)) =
      mean (test N l.val (fun q => a q * Real.exp (lowerScore N l.val J Jz β q))) 1 := by
  rw [test_mean f l.val _ 1 (fun _ => 1) (by simp),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hp : GraphSpin.P N l.val (f.B i) = 0
  · simp [weight,hp]
  have he : lowerScore N l.val J Jz β (charge f i) = -(β*(2*J+Jz)/4) + -β*f.E i := by
    rw [lowerScore,←uniform_level f l.val i hp]
    ring
  rw [weight,Magnet.Frame.prob,←mul_assoc (f.partition β),←mul_assoc (f.partition β),
    mul_div_cancel₀ _ (f.partition_pos β).ne',he,Real.exp_add]
  ring

theorem comparison (f : (system J Jz P).Frame) (r : (system J Jz (uniform N)).Frame)
    (h : Regular P 0) (hn : 0 < N) (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hβ : 0 ≤ β)
    {g : ℝ → ℝ → ℝ} (hg : ∀ x q, 0 ≤ g x q) :
    Real.exp (-(β*(2*J+Jz)/4)) * (r.partition β * statistic r β g) ≤
      f.partition β * statistic f β g := by
  rw [statistic,statistic,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [uniform_trace r,test_mean f _ _ 1 (fun _ => 1) (by simp)]
  refine le_trans (le_of_eq ?_) (domination f h hn hJ hz hβ l (hg _))
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def comparisonFactor (C K c τ : ℝ) :=
  Real.exp (-4 - Volume.lowerCost - windowPrice C K c τ)

theorem comparisonFactor_pos (C K c τ : ℝ) : 0 < comparisonFactor C K c τ :=
  Real.exp_pos _

theorem normalized_comparison (f : (system J Jz P).Frame)
    (r : (system J Jz (uniform N)).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 2 ≤ N) (hc : 0 < c)
    (hK : frob P ≤ K) (hC : 0 ≤ C) (hN : (C+2)*step N ≤ 1)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) (hx : β*J/2 ≤ 2 + C*step N)
    (hy : β*Jz/2+2*τ ≤ 2) (ht : 0 < τ) (ht' : τ ≤ 1)
    {g : ℝ → ℝ → ℝ} (ha : ∀ x q, 0 ≤ g x q) :
    comparisonFactor C K c τ * statistic r β g ≤ statistic f β g := by
  have hn' : 0 < N := by omega
  have hJ := hz.trans_lt hj
  have hp := (critical_limits h hg hn' hc hK hC hN (by positivity : 0 ≤ β*J/2)
    (by positivity : 0 ≤ β*Jz/2) hx hy ht ht' (Volume.lower h hn J Jz β)).1
  have hl := uniform_lower hn hJ.le hz hβ.le
  rw [log_partition f] at hp
  rw [log_partition r] at hl
  have h₁ : f.partition β * comparisonFactor C K c τ ≤
      Real.exp (-(β*(2*J+Jz)/4)) * r.partition β := by
    rw [comparisonFactor,←Real.exp_log (f.partition_pos β),←Real.exp_log (r.partition_pos β),
      ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith only [hp,hl,hN,hx,hy,ht,step_pos hn']
  apply le_of_mul_le_mul_left _ (f.partition_pos β)
  rw [←mul_assoc]
  refine (mul_le_mul_of_nonneg_right h₁ (statistic_nonneg _ _ ha)).trans ?_
  rw [mul_assoc]
  exact comparison f r h hn' hJ.le hz hβ.le ha


end Squeezing.GraphEnergy.Radial
