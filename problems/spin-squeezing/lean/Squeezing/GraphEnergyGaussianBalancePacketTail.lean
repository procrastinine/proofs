module

public import Squeezing.GraphEnergyGaussianBalanceConstants
public import Squeezing.GraphEnergyGaussianGraphs

@[expose] public section

/-!
# A nonvanishing Gaussian tail on the finite lattice

For any prescribed charge threshold, a sufficiently high even
Gaussian moment grows by more than that threshold squared in the
next even degree. A Cauchy–Schwarz estimate transfers this fact
to a positive lower bound on the tail probability.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
namespace Packet
variable {N j k : ℕ} {θ R : ℝ} {n : ℕ → ℕ} {Θ : ℕ → ℝ}


def tail (N : ℕ) (θ R : ℝ) :=
  ∑ i ∈ range (N+1), if R < coordinate N i^2 then probability N θ i else 0

theorem tail_nonneg (N : ℕ) (θ R : ℝ) : 0 ≤ tail N θ R :=
  sum_nonneg fun i _ => by split <;> first | exact probability_nonneg _ _ _ | exact le_rfl

theorem tail_bound (hn : 0 < N) (ht : 0 < θ) (hR : 0 ≤ R) (k : ℕ) :
    gaussianAverage N θ (2*k+2) - R*gaussianAverage N θ (2*k) ≤
      Real.sqrt (tail N θ R * momentBound θ (2*k+2)) := by
  let x (i : ℕ) := if R < coordinate N i^2 then gaussian N θ i else 0
  let y (i : ℕ) := gaussian N θ i * coordinate N i^(2*k+2)
  have he (i : ℕ) : probability N θ i * coordinate N i^(2*k+2) -
      R*(probability N θ i * coordinate N i^(2*k)) ≤ x i * y i := by
    have hh : 0 ≤ coordinate N i^(2*k) := by rw [pow_mul]; positivity
    have hp := probability_nonneg N θ i
    unfold x y
    split
    · rw [←mul_assoc (gaussian N θ i),←sq]
      exact sub_le_self _ (mul_nonneg hR (mul_nonneg hp hh))
    next h =>
      rw [zero_mul,sub_nonpos,pow_add,←mul_assoc,mul_comm R]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt h) (mul_nonneg hp hh)
  rw [gaussianAverage,gaussianAverage,mul_sum,←sum_sub_distrib]
  apply (sum_le_sum (s:=range (N+1)) fun i _ => he i).trans
  apply Real.le_sqrt_of_sq_le
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  have hx : ∑ i ∈ range (N+1), x i^2 = tail N θ R := by
    refine sum_congr rfl fun i _ => ?_
    unfold x
    split <;> simp only [probability,zero_pow (by decide : 2 ≠ 0)]
  rw [hx]
  apply mul_le_mul_of_nonneg_left _ (tail_nonneg _ _ _)
  simpa only [y,mul_pow,probability] using gaussian_moment hn ht (2*k+2)

theorem average_limit (hn : Tendsto n atTop atTop) (h : Tendsto Θ atTop (𝓝 θ))
    (ht : 0 < θ) (k : ℕ) :
    Tendsto (fun i => gaussianAverage (n i) (Θ i) k) atTop
      (𝓝 (TiltedSpin.gaussian (1/θ) k)) := by
  have hv := gaussian_limit h ht k
  have hs := (continuum_limit h ht k).mul (step_tendsto hn)
  rw [mul_zero] at hs
  have he : Tendsto (fun i => gaussianAverage (n i) (Θ i) k -
      TiltedSpin.gaussian (1/Θ i) k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hs
    filter_upwards [hn.eventually (eventually_gt_atTop 0),h.eventually_const_lt ht]
      with i hi hi'
    exact continuum hi hi' k
  have hh := he.add hv
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel _ _

theorem even_pos (ht : 0 < θ) (k : ℕ) : 0 < TiltedSpin.gaussian (1/θ) (2*k) := by
  induction k with
  | zero => simp [TiltedSpin.gaussian]
  | succ k ih =>
    rw [Nat.mul_succ,TiltedSpin.gaussian]
    positivity

theorem tail_positive (hn : Tendsto n atTop atTop) (h : Tendsto Θ atTop (𝓝 θ))
    (ht : 0 < θ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ tail (n i) (Θ i) R := by
  obtain ⟨k,hk⟩ := exists_nat_gt (R*θ)
  let m := TiltedSpin.gaussian (1/θ) (2*k+2) - R*TiltedSpin.gaussian (1/θ) (2*k)
  have hm : 0 < m := by
    unfold m
    rw [TiltedSpin.gaussian,←sub_mul]
    refine mul_pos (sub_pos.mpr ?_) (even_pos ht k)
    rw [←div_eq_mul_one_div,lt_div_iff₀ ht]
    push_cast
    linarith
  let C := |momentBound θ (2*k+2)|+1
  have hc : 0 < C := by unfold C; positivity
  have hh := (average_limit hn h ht (2*k+2)).sub ((average_limit hn h ht (2*k)).const_mul R)
  have hv := (moment_bound_limit h ht (2*k+2)).eventually_lt_const
    (show momentBound θ (2*k+2) < C by unfold C; linarith only [le_abs_self (momentBound θ (2*k+2))])
  refine ⟨(m/2)^2/C,by positivity,?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0),h.eventually_const_lt ht,
    hh.eventually_const_lt (show m/2 < m by linarith),hv] with i hi hi' he hu
  have hx := he.le.trans (tail_bound hi hi' hR k)
  rw [div_le_iff₀ hc]
  apply le_trans _ (mul_le_mul_of_nonneg_left hu.le (tail_nonneg _ _ _))
  exact (pow_le_pow_left₀ (half_pos hm).le hx 2).trans_eq
    (Real.sq_sqrt (Real.sqrt_pos.mp ((half_pos hm).trans_le hx)).le)

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
