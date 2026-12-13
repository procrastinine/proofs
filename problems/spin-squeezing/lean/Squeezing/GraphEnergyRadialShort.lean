module

public import Squeezing.GraphEnergyRadialDomination
public import Squeezing.GraphEnergyRadialTrace

@[expose] public section

/-!
# A positive charge moment on short spin sectors for every hollow regular graph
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

open HybridQuench GibbsSymmetry
variable {D : Op N} {i j k l : Fin N}

def gated (q : ℝ) := if 1 / 64 < q^2 then q^2 else 0

theorem gated_nonneg (q : ℝ) : 0 ≤ gated q := by unfold gated; split <;> positivity

theorem gate_le {x L p : ℝ} (q : ℝ) (hx : 16 ≤ x) (hp : 0 ≤ p) (hl : 0 ≤ L*p) :
    q^2*p - p/64 - L*(q^2*p)/16 ≤ if L ≤ x then gated q*p else 0 := by
  have hr := mul_nonneg (sq_nonneg q) hl
  unfold gated
  by_cases h : L ≤ x
  · rw [ite_eq_left h]
    split
    · linarith only [hp,hr]
    · rename_i hq
      linarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hq) hp,hr]
  · rw [ite_eq_right h]
    linarith only [hp,mul_le_mul_of_nonneg_right (hx.trans (le_of_not_ge h))
      (mul_nonneg (sq_nonneg q) hp)]

def tracialBand (f : (system J Jz P).Frame) (x : ℝ) :=
  ∑ l : Fin (N+1), if GraphSpin.value N l.val / N ≤ x then
    ∑ i, gated (charge f i) * ‖GraphSpin.P N l.val (f.B i)‖^2 else 0

theorem tracial_band (f : (system J Jz P).Frame) (hn : 0 < N) {x : ℝ} (hx : 16 ≤ x) :
    (2:ℝ)^N/8 ≤ tracialBand f x := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun (l : Fin (N+1)) _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun (i : f.ι) _ =>
      gate_le (charge f i) hx (sq_nonneg ‖GraphSpin.P N l.val (f.B i)‖)
        ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans (projected_axial f hn l.val i))
  have hs (p : Prop) [Decidable p] (w : f.ι → ℝ) :
      (∑ i, if p then w i else 0) = if p then ∑ i, w i else 0 := by
    by_cases h : p <;> simp [h]
  simp only [Finset.sum_sub_distrib,←Finset.sum_div,sum_rank f,sum_charge f hn,hs] at hh
  refine le_trans ?_ hh
  linarith only [sum_long f hn,show 0 < (2:ℝ)^N by positivity]

theorem band_comparison (f : (system J Jz P).Frame) (h : Regular P 0) (hn : 0 < N)
    (hJ : 0 ≤ J) (hz : 0 ≤ Jz) (hβ : 0 ≤ β) (x : ℝ) :
    Real.exp (-(β*(2*J+Jz)/4)) * tracialBand f x ≤ f.partition β * shortBand f β x := by
  rw [tracialBand,shortBand,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  split
  · simpa only [gated,mul_ite,mul_zero] using tracial_lower f h hn hJ hz hβ l gated_nonneg
  · simp

/-- The unnormalized charge variance on spin lengths at most 4√N
and scaled charges larger than 1/8 in absolute value. -/
theorem short_lower (f : (system J Jz P).Frame) (h : Regular P 0) (hn : 0 < N)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) {x : ℝ} (hx : 16 ≤ x) :
    Real.exp (-(β*(2*J+Jz)/4)) * 2^N / 8 ≤ f.partition β * shortBand f β x := by
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (tracial_band f hn hx) (Real.exp_pos _).le).trans
    (band_comparison f h hn (hz.trans hj.le) hz hβ.le x)

theorem short_gibbs (h : Regular P 0) (hn : 0 < N)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β) {x : ℝ} (hx : 16 ≤ x) :
    Real.exp (-(β*(2*J+Jz)/4)) * 2^N / 8 ≤
      (system J Jz P).frame.partition β * Mixed.mean (base (xxz 0 J Jz P) β)
        (shortProj N x * (band N ^ 2 * component Z (uniform N))) :=
  (short_lower _ h hn hz hj hβ hx).trans
    (mul_le_mul_of_nonneg_left (shortBand_le _ _ _) (Magnet.Frame.partition_pos _ _).le)


end Squeezing.GraphEnergy.Radial
