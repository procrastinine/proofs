module

public import Squeezing.GraphEnergyMeanPrediction

@[expose] public section

/-!
# A finite measurement in the quantum variational principle

Each outcome can use its own affine test. The bound follows by applying a
tangent to the exponential between the input and output spectral bases.
There are no conditional probabilities to divide by.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open QuarticThermal.Distance

variable {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  {P : ι → Op N} {T : ι → Op N} {q : ι → ℝ}

/-- A finite family of self-adjoint Kraus operators. -/
structure Measurement (P : ι → Op N) : Prop where
  symmetric : ∀ i, (P i).toLinearMap.IsSymmetric
  complete : ∑ i, P i * P i = 1

def compress (P T : ι → Op N) := ∑ i, P i * T i * P i

def channel (P : ι → Op N) (A : Op N) := compress P (fun _ => A)

theorem Measurement.symmetric_compress (h : Measurement P)
    (ht : ∀ i, (T i).toLinearMap.IsSymmetric) :
    (compress P T).toLinearMap.IsSymmetric :=
  sum_symm fun i => sandwich_symmetric (h.symmetric i) (ht i)

theorem Measurement.parseval (h : Measurement P) (v : Space N) :
    ∑ i, ‖P i v‖^2 = ‖v‖^2 := by
  have hf (i) : expval (P i*P i) v = ‖P i v‖^2 := by
    simpa only [mul_one,eval_one] using sandwich_form (h.symmetric i) 1 v
  simpa only [eval_sum,hf,eval_one] using congrArg (fun A => expval A v) h.complete

theorem Measurement.contraction (h : Measurement P) (i : ι) (v : Space N) :
    ‖P i v‖^2 ≤ ‖v‖^2 :=
  (Finset.single_le_sum (f:=fun j => ‖P j v‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (h.parseval v).le

theorem Measurement.tangent (h : Measurement P) (i : ι)
    {A : Op N} {c : ℝ} (ha : A.toLinearMap.IsSymmetric) (hc : Capped A c)
    (B : OrthonormalBasis κ ℂ (Space N)) (y : κ → ℝ) :
    ∑ j, Real.exp (y j) * ((1-y j)*‖P i (B j)‖^2 + expval A (P i (B j))) ≤
      Real.exp c := by
  obtain ⟨b,E,he⟩ := eigenbasis A ha
  have hv (v : Space N) (u : ℝ) :
      Real.exp u * ((1-u)*‖v‖^2 + expval A v) ≤
        ∑ k, Real.exp (expval A (b k))*‖inner ℂ (b k) v‖^2 := by
    rw [Ward.diagonal_form A b E he,←b.sum_sq_norm_inner_right v]
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [level_expval _ _ _ (b.norm_eq_one k) (he k)]
    linarith only [mul_le_mul_of_nonneg_right (Velocity.tangent (E k) u)
      (sq_nonneg ‖inner ℂ (b k) v‖)]
  refine (Finset.sum_le_sum fun j _ => hv (P i (B j)) (y j)).trans ?_
  rw [Finset.sum_comm]
  refine le_trans ?_ (hc.trace ha b)
  have hs (k) (j) : inner ℂ (b k) (P i (B j)) = inner ℂ (P i (b k)) (B j) :=
    (h.symmetric i _ _).symm
  refine Finset.sum_le_sum fun k _ => ?_
  simp_rw [hs,←Finset.mul_sum,B.sum_sq_norm_inner_left]
  have hu := h.contraction i (b k)
  rw [b.norm_eq_one,one_pow] at hu
  exact mul_le_of_le_one_right (Real.exp_pos _).le hu

theorem Measurement.capped (h : Measurement P)
    (ht : ∀ i, (T i).toLinearMap.IsSymmetric) (hc : ∀ i, Capped (T i) (q i))
    {r : ℝ} (hr : ∑ i, Real.exp (q i) ≤ Real.exp r) : Capped (compress P T) r := by
  have ha := h.symmetric_compress ht
  obtain ⟨b,E,he⟩ := eigenbasis _ ha
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [capped_iff ha he]
  refine le_trans ?_ hr
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    h.tangent i (ht i) (hc i) b E
  rw [Finset.sum_comm] at hs
  apply le_trans _ hs
  refine Finset.sum_le_sum fun j _ => ?_
  have hf := level_expval _ _ _ (b.norm_eq_one j) (he j)
  rw [compress,eval_sum] at hf
  simp_rw [sandwich_form (h.symmetric _)] at hf
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,h.parseval,b.norm_eq_one,
    one_pow,mul_one,hf,sub_add_cancel,mul_one,boltzmann,neg_neg,one_mul]

theorem compress_add (P T R : ι → Op N) :
    compress P (fun i => T i + R i) = compress P T + compress P R := by
  simp only [compress,mul_add,add_mul,Finset.sum_add_distrib]

theorem compress_sub (P T R : ι → Op N) :
    compress P (fun i => T i - R i) = compress P T - compress P R := by
  simp only [compress,mul_sub,sub_mul,Finset.sum_sub_distrib]

theorem compress_scale (P T : ι → Op N) (a : ℝ) :
    compress P (fun i => (a:ℂ) • T i) = (a:ℂ) • compress P T := by
  simp only [compress,GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,Finset.smul_sum]

theorem channel_add (P : ι → Op N) (A B : Op N) :
    channel P (A+B) = channel P A + channel P B :=
  compress_add P (fun _ => A) (fun _ => B)

theorem channel_sub (P : ι → Op N) (A B : Op N) :
    channel P (A-B) = channel P A - channel P B :=
  compress_sub P (fun _ => A) (fun _ => B)

theorem channel_scale (P : ι → Op N) (A : Op N) (a : ℝ) :
    channel P ((a:ℂ) • A) = (a:ℂ) • channel P A :=
  compress_scale P (fun _ => A) a

theorem channel_sum (P : ι → Op N) (F : κ → Op N) :
    channel P (∑ j, F j) = ∑ j, channel P (F j) := by
  simp only [channel,compress,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem Measurement.unital (h : Measurement P) : channel P 1 = 1 := by
  simpa only [channel,compress,mul_one] using h.complete

end Squeezing.GraphEnergy.Sharp
