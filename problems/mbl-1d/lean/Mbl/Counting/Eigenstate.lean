module

public import Mbl.Counting.BlockWindow
public import Mbl.Counting.OneCut
public import Mbl.LateTime.OperatorAverage

/-!
# Eigenstate probabilities give a finite-time return bound

Resolve the left charge by an arbitrary projective measurement. The
triangular time average of the probability of returning to the same
outcome dominates the mean, over any orthonormal energy eigenbasis, of
the sum of squared probabilities of the measured sectors. Equal-energy
blocks may be arbitrarily large.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open Mbl.LateTime (expectation mean mean_entry mean_coords mean_const orbit_continuous
  diagonal_square)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U X : Matrix K K ℂ} {E : K → ℝ} {T : ℝ}

/-- Probability that the same sector is measured before and after evolution. -/
def returnProb (P : I → Matrix K K ℂ) (H : Matrix K K ℂ) (t : ℝ) :=
  ∑ m, joint P (tracial K) (propagator H (-t)) m m

/-- A return is in the transfer interval for every assignment of readings,
including repeated readings. -/
theorem returnProb_le_inRange (P : I → Matrix K K ℂ) (m : I → ℝ)
    (H : Matrix K K ℂ) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    returnProb P H t ≤ inRange P m H t a := by
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun j =>
    if |m j - m i| ≤ a then joint P (tracial K) (propagator H (-t)) i j else 0)
    (fun j _ => ?_) (mem_univ i))
  · simp only [sub_self, abs_zero, ite_eq_left ha, le_refl]
  · split_ifs
    · exact joint_nonneg tracial_pos _ _ _
    · exact le_rfl

/-- The time average of an orbit leaves every equal-energy entry unchanged. -/
lemma mean_equal_energy (hH : H.IsHermitian) (hU : U ∈ unitary (Matrix K K ℂ))
    (hE : coords U H = realDiag E) (X : Matrix K K ℂ) (hT : 0 < T)
    {i j : K} (he : E i = E j) :
    coords U (mean (orbit H X) T) i j = coords U X i j := by
  have hc := orbit_continuous hH X
  have hcu : Continuous (fun t => coords U (orbit H X t)) :=
    (continuous_const.mul hc).mul continuous_const
  rw [← mean_coords hc, ← mean_entry hcu]
  simp only [coords_orbit_apply hU hE, he, sub_self, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_mul, mean_const hT]

theorem zeroWeight_le_triangular (hH : H.IsHermitian) (hX : X.IsHermitian)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hE : coords U H = realDiag E) (hT : 0 < T) :
    zeroWeight E (coords U X) ≤ triangular (corr H X) T := by
  rw [Block.triangular_corr hH hX, ← coords_hsSq hU, hsSq_eq_sum, zeroWeight]
  refine div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) (by positivity)
  split_ifs with he
  · rw [mean_equal_energy hH hU hE X hT he]
  · exact Complex.normSq_nonneg _

private lemma same_outcome (hH : H.IsHermitian) (hp : Projective P) (m : I) (t : ℝ) :
    joint P (tracial K) (propagator H (-t)) m m = corr H (P m) t := by
  classical
  simpa [charge, ite_mul, ite_smul] using
    Block.joint_corr hH hp (fun i => if i = m then 1 else 0) t

/-- The part of the return probability supported on equal-energy pairs
is already a lower bound in each finite time window. -/
theorem return_zeroWeight (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hE : coords U H = realDiag E) (hT : 0 < T) :
    ∑ m, zeroWeight E (coords U (P m)) ≤ triangular (returnProb P H) T := by
  have hc (m : I) : Continuous (corr H (P m)) := by
    rw [funext (corr_eq_cos_sum hU hE (hp.positive m).isHermitian)]
    fun_prop
  have hw (m : I) : Continuous (fun t => 2 * (T-t) / T^2 * corr H (P m) t) :=
    Continuous.mul (by fun_prop) (hc m)
  unfold triangular returnProb
  simp_rw [same_outcome hH hp, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hw i).intervalIntegrable _ _)]
  exact sum_le_sum fun i _ => zeroWeight_le_triangular hH (hp.positive i).isHermitian hU hE hT

/-- The eigenstate distribution of the measured sectors. -/
def sectorProb (P : I → Matrix K K ℂ) (U : Matrix K K ℂ) (i : K) (m : I) :=
  expectation (coords U (P m)) i

omit [Fintype I] in
lemma sectorProb_nonneg (hp : Projective P) (U : Matrix K K ℂ) (i : K) (m : I) :
    0 ≤ sectorProb P U i m :=
  (Complex.nonneg_iff.mp ((hp.positive m).conjTranspose_mul_mul_same U).diag_nonneg).1

lemma sectorProb_sum (hp : Projective P) (hU : U ∈ unitary (Matrix K K ℂ)) (i : K) :
    ∑ m, sectorProb P U i m = 1 := by
  rw [show (1 : ℝ) = ((coords U 1) i i).re by rw [coords_one hU, one_apply_eq, Complex.one_re]]
  rw [← sum_projections hp]
  simp only [sectorProb, expectation, coords, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
    Complex.re_sum]

/-- The probability of an unchanged sector in every positive triangular
window is at least the mean of the eigenstate collision probabilities. -/
theorem eigenstate_return (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hE : coords U H = realDiag E) (hT : 0 < T) :
    (∑ i, ∑ m, sectorProb P U i m ^ 2) / (Fintype.card K : ℝ) ≤
      triangular (returnProb P H) T := by
  refine le_trans ?_ (return_zeroWeight hH hp hU hE hT)
  rw [sum_comm, Finset.sum_div]
  refine sum_le_sum fun m _ => div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => ?_) (by positivity)
  have he := diagonal_square (coords_hermitian U (hp.positive m).isHermitian) i
  rw [sectorProb, ← he]
  refine le_trans ?_ (single_le_sum (f := fun j =>
    if E i = E j then Complex.normSq (coords U (P m) i j) else 0) (fun j _ => ?_) (mem_univ i))
  · simp
  · split_ifs
    · exact Complex.normSq_nonneg _
    · exact le_rfl

/-- A fraction b of eigenstates, each with one reading of probability
at least ε, contributes at least b ε². The reading can depend on the
eigenstate. -/
theorem eigenstate_fraction (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hE : coords U H = realDiag E) (hT : 0 < T)
    {s : Finset K} {b ε : ℝ} (hb : b ≤ (s.card : ℝ) / (Fintype.card K : ℝ))
    (hε : 0 ≤ ε) (hs : ∀ i ∈ s, ∃ m, ε ≤ sectorProb P U i m) :
    b * ε ^ 2 ≤ triangular (returnProb P H) T := by
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans
    (le_trans ?_ (eigenstate_return hH hp hU hE hT))
  rw [div_mul_eq_mul_div, ← nsmul_eq_mul, ← sum_const]
  refine div_le_div_of_nonneg_right (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _))) (by positivity)
  refine sum_le_sum fun i hi => ?_
  obtain ⟨m,hm⟩ := hs i hi
  exact (pow_le_pow_left₀ hε hm 2).trans
    (single_le_sum (f := fun m => sectorProb P U i m ^ 2) (fun _ _ => sq_nonneg _) (mem_univ m))

end Mbl.Counting
