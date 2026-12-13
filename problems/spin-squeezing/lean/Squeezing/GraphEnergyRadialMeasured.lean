module

public import Squeezing.GraphEnergyRadialCharacteristic
public import Squeezing.GraphEnergyGaussianGraphs

@[expose] public section

/-!
# Joint measurements of energy and axial charge for the XXZ Hamiltonian
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

def score (f : w.Frame) (β : ℝ) (i : f.ι) := -β*f.E i
def energy (f : w.Frame) (β J m : ℝ) (i : f.ι) :=
  yCoord N (β*J/2) m (score f β i)

theorem score_eq_energy (f : w.Frame) (hβ : 0 < β) (hJ : 0 < J) (m : ℝ) (i : f.ι) :
    energy f β J m i = (-2*f.E i/(J*N)-m^2) / step N := by
  rw [energy,yCoord,score]
  congr 2
  ring_nf
  field_simp

theorem score_law (f : w.Frame) (β : ℝ) (i : f.ι) :
    law (score f β) (-1) i = f.prob β i := by
  simp only [law,partition,boltzmann,score,neg_neg,one_mul,Magnet.Frame.prob,
    Magnet.Frame.partition]

theorem score_eigen (f : (system J Jz P).Frame) (β : ℝ) (i : f.ι) :
    coupling P (β*J/2) (β*Jz/2) (f.B i) = (score f β i:ℂ) • f.B i := by
  rw [MeanField.score_eq,smul_apply]
  change ((-β:ℝ):ℂ) • ((system J Jz P).H (f.B i)) = _
  rw [f.hE,smul_smul,←Complex.ofReal_mul]
  rfl

def weightedChar (f : w.Frame) (β J m : ℝ) (α : ℝ → ℝ) (t : ℝ) :=
  ∑ i, ((f.prob β i * α (charge f i):ℝ):ℂ) *
    Complex.exp (((t*energy f β J m i:ℝ):ℂ)*Complex.I)

theorem NormalEstimate.weighted_bound (f : (system J Jz P).Frame)
    {R : ℝ} (e : NormalEstimate P (β*J/2) (β*Jz/2) m c f.B (score f β) R)
    (ha : ∀ z, |α z| ≤ 1) (t : ℝ) :
    ‖weightedChar f β J m α t -
      ((gaussian (β*J/2) m t * ∑ i, f.prob β i * α (charge f i):ℝ):ℂ)‖ ≤
      fourierCost (β*J/2) (β*Jz/2) m c t * (step N * R) := by
  let _ := f.inhabited
  have he := e.fourier f.hq ha t
  simpa only [weightedChar,characteristic,weightedMass,score_law,energy,Gaussian.charge,
    mul_comm (step N) (f.charge _)] using he

def jointChar (f : w.Frame) (β J m t s : ℝ) :=
  ∑ i, (f.prob β i:ℂ) * Complex.exp (((t*energy f β J m i + s*charge f i:ℝ):ℂ)*Complex.I)

theorem joint_decomp (f : w.Frame) (β J m t s : ℝ) :
    jointChar f β J m t s = weightedChar f β J m (fun z => Real.cos (s*z)) t +
      weightedChar f β J m (fun z => Real.sin (s*z)) t * Complex.I := by
  rw [jointChar,weightedChar,weightedChar,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_ofReal_mul_I (s * charge f i)]
  push_cast
  ring

theorem NormalEstimate.joint_bound (f : (system J Jz P).Frame)
    {R : ℝ} (e : NormalEstimate P (β*J/2) (β*Jz/2) m c f.B (score f β) R)
    (t s : ℝ) :
    ‖jointChar f β J m t s - (gaussian (β*J/2) m t:ℂ) *
      Gaussian.characteristic (system J Jz P).H (system J Jz P).Q β s‖ ≤
      2 * fourierCost (β*J/2) (β*Jz/2) m c t * (step N * R) := by
  have hx := e.weighted_bound f
    (α:=fun z => Real.cos (s*z)) (fun z => Real.abs_cos_le_one _) t
  have hy := e.weighted_bound f
    (α:=fun z => Real.sin (s*z)) (fun z => Real.abs_sin_le_one _) t
  rw [←Gaussian.characteristic_re f,Complex.ofReal_mul] at hx
  rw [←Gaussian.characteristic_im f,Complex.ofReal_mul] at hy
  rw [joint_decomp]
  let H := Gaussian.characteristic (system J Jz P).H (system J Jz P).Q β s
  let G := (gaussian (β*J/2) m t:ℂ)
  have hh (x y : ℂ) : x + y*Complex.I-G*H = x-G*H.re + (y-G*H.im)*Complex.I := by
    conv_lhs => rw [←Complex.re_add_im H]
    ring
  rw [hh]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one]
  exact (add_le_add hx hy).trans_eq (by ring)

theorem joint_bound (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hv : 0 ≤ Jz) (hj : Jz < J) (hm : Ordered (β*J/2) m)
    (t s : ℝ) :
    ‖jointChar f β J m t s - (gaussian (β*J/2) m t:ℂ) *
      Gaussian.characteristic (system J Jz P).H (system J Jz P).Q β s‖ ≤
      2 * fourierCost (β*J/2) (β*Jz/2) m c t * (step N * rate P) := by
  let _ := f.inhabited
  exact (normal_estimate h hg hn hc (show 0 ≤ β*Jz/2 by positivity) (by gcongr)
    hm (score_eigen f β)).joint_bound f t s


end Squeezing.GraphEnergy.Radial
