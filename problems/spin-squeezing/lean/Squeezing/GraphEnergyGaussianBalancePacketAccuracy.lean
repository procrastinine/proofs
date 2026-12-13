module

public import Squeezing.GraphEnergyGaussianBalancePacketBudget

@[expose] public section

/-!
# Simultaneous physical and auxiliary tests of packet convergence

The window may grow with the volume. The relevant length comparison
then uses the squared spin divided by the volume and by one plus the
square of the largest time in the window.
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

variable {B v : ℝ}


def Accurate (s : Ladders N) (w : Magnet N) (β a t ε : ℝ) : Prop :=
  let σ := s.output w β t
  let τ := s.reference w β a t
  (∀ K, Contracts K → ‖read K (sandwich (weight N) (s.chart σ)) -
    read K (sandwich (weight N) τ)‖ < ε) ∧
  (∀ K, Contracts K → ‖read K (s.chart σ) - read K τ‖ < ε) ∧
  ∀ A : Op N, ‖A‖ ≤ 1 → ‖basisTrace (A*σ) - read (s.chart A) τ‖ < ε

def UniformPacket (W : ∀ i, Magnet (n i)) (b A u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    ∀ (s : Ladders (n i)) (t : ℝ), |t| ≤ |u i| → Accurate s (W i) (b i) (A i) t ε

def WindowEscape (W : ∀ i, Magnet (n i)) (b u : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R →
    Tendsto (fun i => shortProbability (W i) (b i) (R*(1+u i^2))) atTop (𝓝 0)

theorem Ladders.accurate (s : Ladders N) (hq : w.Q = jz N) (hβ : 0 < β)
    (ha : 0 < a) (hn : 0 < N) {x ε : ℝ}
    (h : sqNorm (centered (β*a) (s.block (amplitude w β a t))) ≤ x)
    (hε : angleCost (β*a) x < ε) : Accurate s w β a t ε := by
  have hc := (amplitude_law w.frame β a t).commutes
  rw [hq] at hc
  have hu : stackNorm (s.block (amplitude w β a t)) = 1 :=
    (s.totalHS hc).trans (amplitude_law w.frame β a t).unit
  have hh (K : ℕ → ℕ → Op N) (hk : Contracts K) :=
    (angle_bound (chirp_weight N a t) hk hn (mul_pos hβ ha) hu h).trans_lt hε
  unfold Accurate
  dsimp only
  refine ⟨fun K hk => ?_,fun K hk => ?_,fun A hA => ?_⟩
  · rw [s.weighted_deviation hq]
    exact hh K hk
  · rw [s.actual_deviation hq,discount_deviation]
    exact hh _ (discount_contracts hk)
  rw [s.physical_deviation hq]
  exact hh _ (discount_contracts (s.chart_contracts hA))

theorem UniformPacket.realizable (h : UniformPacket W b A u) (hn : Tendsto n atTop atTop) :
    Realizable W b A := by
  intro ε hε
  filter_upwards [h ε hε,hn.eventually (eventually_gt_atTop 0)] with i hi hi'
  have he := hi (ladders hi') (u i) le_rfl
  exact ⟨ladders hi',u i,(ladders hi').output (W i) (b i) (u i),he.2.1⟩

theorem angle_continuous {Θ X : ℕ → ℝ} {x : ℝ}
    (ht : 0 < θ) (h : Tendsto Θ atTop (𝓝 θ)) (he : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i => angleCost (Θ i) (X i)) atTop (𝓝 (angleCost θ x)) := by
  have hu := (moment_bound_limit h ht 1).const_add 1
  exact (((he.mul ((he.add hu).const_mul 2)).sqrt).add
    (hu.mul he).sqrt).add (hu.mul he.sqrt)

theorem resource_limit (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a))
    (ht : 0 < β*a) (B : ℝ) :
    Tendsto (fun i => resource (b i) (A i) B) atTop (𝓝 (resource β a B)) := by
  have h := hb.mul ha
  have hp := ((moment_bound_limit h ht 1).const_add 2).const_mul 2
  have hg := (hb.div_const 2).mul (h.div_const 2).rexp
  have hu := ((((hg.pow 2).add_const 1).const_mul 16).mul_const B).add (h.rexp.const_mul 2)
  exact hp.mul ((((fit_cost_limit ht h).mul hu).add_const _).const_mul 2)

theorem window_limit (hb : Tendsto b atTop (𝓝 β)) (ha : Tendsto A atTop (𝓝 a))
    (ht : 0 < β*a) (B : ℝ) (hR : 0 < R) (h : WindowEscape W b u) :
    Tendsto (fun i => windowCost (W i) (b i) (A i) B R (u i)) atTop
      (𝓝 (resource β a B / R)) := by
  have hp := ((moment_bound_limit (hb.mul ha) ht 1).const_add 2).const_mul 2
  have he := ((resource_limit hb ha ht B).div_const R).add
    (hp.mul ((h R hR).mul_const (20*(1+B))).sqrt)
  simpa only [zero_mul,Real.sqrt_zero,mul_zero,add_zero] using! he

theorem threshold (ht : 0 < θ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ angleCost θ (B/R) < ε := by
  have hg := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop B
  have he := angle_cost_limit ht tendsto_const_nhds hg
  obtain ⟨i,hi,hi'⟩ := ((eventually_gt_atTop 0).and (he.eventually_lt_const hε)).exists
  exact ⟨i,by positivity,hi'⟩

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
