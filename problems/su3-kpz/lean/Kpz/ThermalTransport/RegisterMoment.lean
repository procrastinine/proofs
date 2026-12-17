import Kpz.ThermalTransport.ProjectionWave
import Kpz.ThermalTransport.FreshRun

/-!
# A single register moment controlling all local tests

We use the sum of the errors for the auxiliary matrix units. Weighting
by the length suffices to bound both the Hilbert error and the error
in every packet. The moment is finite for every absorbing gate.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α]
    {d r : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (R : Gate α d)

/-- Cost of the step following a buffer of k+1 fresh sites. -/
def registerStep (k : ℕ) :=
  stepCost η β * ∑ a, ∑ b, correctionBound η (β/2)^4 *
    thermal η β (residual (registerSweep R (Matrix.single a b 1) (k+1)))

theorem registerStep_nonneg (k : ℕ) : 0 ≤ registerStep η β R k :=
  mul_nonneg (stepCost_nonneg _ _) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (thermal_nonneg _ _ _))

theorem registerStep_bound [Nonempty α] (A : Joint α d (r+1)) (k : ℕ) :
    stepCost η β * raw η β R A (k+1) ≤ ‖A‖ * registerStep η β R k := by
  rw [registerStep,mul_left_comm ‖A‖]
  apply mul_le_mul_of_nonneg_left _ (stepCost_nonneg _ _)
  simp only [Finset.mul_sum]
  exact error_le η β R A k

def weightedStep (k : ℕ) := ((k:ℝ)+1) * registerStep η β R k

theorem weightedStep_nonneg (k : ℕ) : 0 ≤ weightedStep η β R k :=
  mul_nonneg (by positivity) (registerStep_nonneg _ _ _ _)

/-- A bound on register errors beginning at length b+1. -/
def registerTail (b : ℕ) := ∑' k, weightedStep η β R (k+b)

theorem registerTail_nonneg (b : ℕ) : 0 ≤ registerTail η β R b :=
  tsum_nonneg fun _ => weightedStep_nonneg _ _ _ _

theorem registerTail_limit : Tendsto (registerTail η β R) atTop (𝓝 0) :=
  tendsto_sum_nat_add (weightedStep η β R)

variable {R} [Nonempty α]

theorem weightedStep_summable {C c L : ℝ} (ha : R.Absorbs C c L) (hc : 0 < c) (hL : 0 < L) :
    Summable (weightedStep η β R) := by
  have he (a b : α) : Summable (fun k : ℕ => ((k:ℝ)+1) *
      thermal η β (residual (registerSweep R (Matrix.single a b 1) (k+1)))) := by
    obtain ⟨c',K,hc',_,h⟩ := register_decay η β ha hc hL (Matrix.single a b 1)
    have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r := Real.exp (-c'))
      (by rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_lt_one_iff]; exact neg_lt_zero.mpr hc')
    apply (((summable_nat_add_iff 1).mpr hs).mul_left K).of_nonneg_of_le
      (fun _ => mul_nonneg (by positivity) (thermal_nonneg _ _ _)) ?_
    intro k
    refine (mul_le_mul_of_nonneg_left (h k) (by positivity : (0:ℝ) ≤ k+1)).trans_eq ?_
    rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,pow_one,mul_comm (-c')]
    ring
  have hs := (summable_sum (s := Finset.univ) fun a _ =>
    summable_sum (s := Finset.univ) fun b _ =>
      (he a b).mul_left (correctionBound η (β/2)^4)).mul_left (stepCost η β)
  refine hs.congr fun k => ?_
  simp only [weightedStep,registerStep,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

variable {η β}

namespace GibbsLimit
variable (G : GibbsLimit η β)

theorem packetFactor_ge (r : ℕ) : 1 ≤ G.packetFactor r := by
  have h₀ := G.tailMass_nonneg
  apply Real.one_le_sqrt.mpr
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) h₀

theorem packetFactor_mono : Monotone G.packetFactor := by
  intro r s hrs
  unfold packetFactor
  gcongr

theorem packetFactor_step (k r : ℕ) :
    G.packetFactor (k+1+1+r) ≤ ((k:ℝ)+1) * G.packetFactor (r+2) := by
  have hp := G.tailMass_nonneg
  unfold packetFactor
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have h₀ : (1:ℝ) ≤ k+1 := by simp
  calc
    _ ≤ ((k:ℝ)+1) * (4*G.margin*((r+2:ℕ):ℝ)+1+G.tailMass) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) G.margin),
        mul_nonneg (by positivity : (0:ℝ) ≤ k * (G.margin:ℝ)) (Nat.cast_nonneg (α := ℝ) r)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem packet_increment_bound (R : Gate α d) (A : Joint α d (2*r+1))
    (k : ℕ) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W (G.form.embed (projection R r A (k+1+1) - projection R r A (k+1)))‖ ≤
      G.packetFactor (r+2) * ‖A‖ * weightedStep η β R k := by
  refine (G.packet_increment R A (k+1) p W).trans ((mul_le_mul (G.packetFactor_step k r)
    (registerStep_bound η β R A k)
    (mul_nonneg (stepCost_nonneg _ _) (raw_nonneg _ _ _ _ _))
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).trans_eq ?_)
  unfold weightedStep
  ring

theorem projection_packet {A : Joint α d (2*r+1)} {x : G.form.H}
    (hs : Summable (weightedStep η β R))
    (h : Tendsto (fun k => G.form.embed (projection R r A k)) atTop (𝓝 x))
    (b : ℕ) (p : ℝ) (W : ℕ) :
    ‖G.equilibrium.packet p W (x - G.form.embed (projection R r A (b+1)))‖ ≤
      G.packetFactor (r+2) * ‖A‖ * registerTail η β R b := by
  have he := G.packet_tail (h.comp (tendsto_add_atTop_nat 1))
    (hs.mul_left (G.packetFactor (r+2) * ‖A‖)) b p W (by
      intro j
      simpa only [map_sub,Function.comp_apply] using G.packet_increment_bound R A j p W)
  rw [registerTail,← tsum_mul_left]
  exact he

end GibbsLimit
end Kpz.ThermalTransport
