module

public import Squeezing.VelocityPointerRadial
public import Squeezing.VelocityDirectTransfer

@[expose] public section

/-!
# Output density of the phase measurement

The spin ensemble is the unconditional output of a finite quantum instrument.
Its charge-invariant means can be computed with the random unitary channel,
but alignment is estimated using the individual feedback outcomes.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open QuarticThermal.Distance

variable {N : ℕ} {H Q A X Y S : Op N} {β : ℝ}
  {ι : Type*} [Fintype ι]

def base (H : Op N) (β : ℝ) := gibbsRoot H β * gibbsRoot H β

def ensemble (H : Op N) (T : ι → Op N) (β : ℝ) :=
  ∑ j, T j * base H β * star (T j)

theorem base_trace (h : H.toLinearMap.IsSymmetric) (β : ℝ) : basisTrace (base H β) = 1 := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  rw [base,root_sq h,trace_smul,gibbs_partition he]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos E β).ne')

theorem base_mean (h : H.toLinearMap.IsSymmetric) (A : Op N) (β : ℝ) :
    mean (base H β) A = gibbs H A β := by
  rw [mean,base,root_sq h,scalar_mul,trace_smul,mul_comm,←div_eq_mul_inv]
  rfl

theorem trace_sum (T : ι → Op N) : basisTrace (∑ j, T j) = ∑ j, basisTrace (T j) := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  simp only [trace_basis _ b,sum_apply,inner_sum]
  rw [Finset.sum_comm]

theorem mean_sum (ρ : Op N) (T : ι → Op N) : mean ρ (∑ j, T j) = ∑ j, mean ρ (T j) := by
  simp only [mean,Finset.mul_sum,trace_sum,Complex.re_sum]

theorem gibbs_sum (h : H.toLinearMap.IsSymmetric) (T : ι → Op N) (β : ℝ) :
    gibbs H (∑ j, T j) β = ∑ j, gibbs H (T j) β := by
  simp only [←base_mean h,mean_sum]

theorem gram_nonneg (A : Op N) : 0 ≤ A * star A := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mpr
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (by
    change star (A*star A) = _
    rw [star_mul,star_star]),fun v => ?_⟩
  change 0 ≤ (inner ℂ (A (star A v)) v).re
  rw [←ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.star_eq_adjoint,norm_square]
  positivity

theorem ensemble_positive (h : H.toLinearMap.IsSymmetric) (T : ι → Op N) (β : ℝ) :
    0 ≤ ensemble H T β := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hs : star (gibbsRoot H β) = gibbsRoot H β :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (root_symmetric h)
  have ht := gram_nonneg (T i * gibbsRoot H β)
  rw [star_mul,hs,←mul_assoc,mul_assoc (T i)] at ht
  exact ht

theorem ensemble_dual (H : Op N) (T : ι → Op N) (β : ℝ) (A : Op N) :
    basisTrace (ensemble H T β * A) =
      basisTrace (base H β * ∑ j, star (T j)*A*T j) := by
  rw [ensemble,Finset.sum_mul,trace_sum,Finset.mul_sum,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]
  rw [cyclic]
  simp only [mul_assoc]

theorem ensemble_trace (h : H.toLinearMap.IsSymmetric) {T : ι → Op N}
    (ht : ∑ j, star (T j)*T j = 1) (β : ℝ) : basisTrace (ensemble H T β) = 1 := by
  have he := ensemble_dual H T β 1
  simp only [mul_one,ht,base_trace h] at he
  exact he

theorem ensemble_mean (h : H.toLinearMap.IsSymmetric) (T : ι → Op N) (β : ℝ) (A : Op N) :
    mean (ensemble H T β) A = ∑ j, gibbs H (star (T j)*A*T j) β := by
  rw [mean,ensemble_dual,←gibbs_sum h,←base_mean h]
  rfl

theorem ensemble_sq (h : H.toLinearMap.IsSymmetric) (T : ι → Op N) (β : ℝ) (A : Op N) :
    Ward.prepared (ensemble H T β) A ^ 2 = ∑ j, thermal H (A*T j) β ^ 2 := by
  rw [Ward.prepared_sq (ensemble_positive h _ _),ensemble_mean h]
  simp only [thermal_sq h,star_mul,mul_assoc]

theorem ensemble_bound (h : H.toLinearMap.IsSymmetric) {T : ι → Op N} {L : ℝ}
    (hb : ∀ v : Space N, ∑ i, ‖A (T i v)‖^2 ≤ L * ‖v‖^2) (β : ℝ) :
    Ward.prepared (ensemble H T β) A ^ 2 ≤ L := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  rw [ensemble_sq h]
  simp only [thermal_basis he,mul_apply_eq_comp]
  rw [Finset.sum_comm]
  conv_rhs => rw [←one_mul L,←sum_law E β,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (by simpa only [b.norm_eq_one,one_pow,mul_one] using hb (b i))
    (law_pos E β i).le

def state (H Q : Op N) (p : Meter X) (s : Meter Y) (w : ℕ) (β : ℝ) :=
  ensemble H (aligned (w:=w) Q p s) β

theorem state_trace (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (β : ℝ) :
    basisTrace (state H Q p s w β) = 1 := by
  apply ensemble_trace h
  simpa only [mul_one,normalized p s] using aligned_channel p s hq (Commute.one_right _) w

theorem state_compatible (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (p : Meter X) (s : Meter Y) (w : ℕ) [NeZero w] (β : ℝ) :
    Compatible H Q (state H Q p s w β) (discard (w:=w) p s) β := by
  refine ⟨ensemble_positive h _ _,fun A ha => ?_⟩
  rw [state,ensemble_mean h,←gibbs_sum h,aligned_channel p s hq ha,gibbs_sum h]

theorem state_skew (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (p : Meter X) (s : Meter Y) (ha : Charged Q (X+Complex.I • Y) 1)
    (hx : star X = X) (hy : star Y = Y) (w : ℕ) [NeZero w] (β : ℝ) :
    Ward.prepared (state H Q p s w β) ((X+Complex.I • Y)-star (X+Complex.I • Y)) ^ 2 ≤
      4 * loss X Y w := ensemble_bound h (aligned_skew p s hq ha hx hy w) β

theorem state_absolute (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (p : Meter X) (s : Meter Y) (ha : Charged Q (X+Complex.I • Y) 1)
    (hx : star X = X) (hy : star Y = Y) (hs : Absolute (X+Complex.I • Y) S)
    (w : ℕ) [NeZero w] (β : ℝ) :
    Ward.prepared (state H Q p s w β) ((X+Complex.I • Y)-S) ^ 2 ≤
      6 * loss X Y w := ensemble_bound h (aligned_absolute p s hq ha hx hy hs w) β

end Squeezing.Velocity.Pointer
