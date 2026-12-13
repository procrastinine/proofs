module

public import Squeezing.GraphEnergyGaussianBalancePacketForbidden
public import Squeezing.GraphEnergyGaussianBalancePacketCanonical
public import Squeezing.GraphEnergyRadialProjection

@[expose] public section

/-!
# A necessary condition for a physical Gaussian packet

A Gaussian product can be approximated by physical states only if
the squared spin divided by the volume tends to infinity in
probability. The obstruction works even if the approximating physical
state and the time are chosen arbitrarily.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset GibbsSymmetry RotationSpectrum.Radius
namespace Packet
variable {N : ℕ} {w : Magnet N} {β a t R θ C : ℝ}
variable {n : ℕ → ℕ} {W : ∀ i, Magnet (n i)} {b A u : ℕ → ℝ}


def shortProbability (w : Magnet N) (β R : ℝ) :=
  mean (base w.H β) (Radial.shortProj N R)

theorem short_eq (hn : 0 < N) (R : ℝ) : short N R = Radial.shortProj N R := by
  rw [short,scale,Radial.shortProj,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  simp only [div_le_iff₀ (by positivity : 0 < (N:ℝ)),mul_comm R]
  split <;> simp only [Complex.ofReal_one,Complex.ofReal_zero,one_coeff,zero_coeff]

theorem short_probability (w : Magnet N) (hn : 0 < N) (β R : ℝ) :
    shortProbability w β R = hs (short N R * gibbsRoot w.H β)^2 := by
  rw [shortProbability,←short_eq hn,←short_trace,root_star w.hH,mean,base,cyclic]

theorem Ladders.forbidden_bound (s : Ladders N) (hn : 0 < N) (hq : w.Q = jz N)
    (β a t R : ℝ) (T : Op N) :
    tail N (β*a) R * shortProbability w β R ≤
      ‖read (forbidden N R) (s.chart T) - read (forbidden N R) (s.reference w β a t)‖ := by
  have hc := (root_law w.frame β).commutes
  rw [hq] at hc
  rw [s.forbidden_zero hn,zero_sub,norm_neg,Ladders.reference,
    ←s.chart_density (root_law w.frame β) hq]
  apply le_trans _ (Complex.re_le_norm _)
  rw [forbidden_product (chirp_unit N a t),s.marginal_trace hc,short_probability w hn]

def Escapes (W : ∀ i, Magnet (n i)) (b : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → Tendsto (fun i => shortProbability (W i) (b i) R) atTop (𝓝 0)

def Realizable (W : ∀ i, Magnet (n i)) (b A : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∃ (s : Ladders (n i)) (t : ℝ) (T : Op (n i)), ∀ K, Contracts K →
      ‖read K (s.chart T) - read K (s.reference (W i) (b i) (A i) t)‖ < ε

theorem necessary (hn : Tendsto n atTop atTop) (hq : ∀ᶠ i in atTop, (W i).Q = jz (n i))
    (ht : 0 < θ) (hθ : Tendsto (fun i => b i*A i) atTop (𝓝 θ)) (h : Realizable W b A) :
    Escapes W b := by
  intro R hR
  obtain ⟨c,hc,hc'⟩ := tail_positive hn hθ ht hR.le
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    rw [short_probability _ hi]
    exact hx.trans_le (sq_nonneg _)
  intro x hx
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hq,hc',h (c*x) (mul_pos hc hx)]
    with i hi hq' hi' h'
  obtain ⟨s,t,T,hT⟩ := h'
  have hs : 0 ≤ shortProbability (W i) (b i) R := by
    rw [short_probability _ hi]
    exact sq_nonneg _
  apply lt_of_mul_lt_mul_left _ hc.le
  exact ((mul_le_mul_of_nonneg_right hi' hs).trans
    (s.forbidden_bound hi hq' (b i) (A i) t R T)).trans_lt (hT _ (forbidden_contracts _ _))

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
