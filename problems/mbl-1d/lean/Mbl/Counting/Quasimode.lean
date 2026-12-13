module

public import Mbl.Counting.QuasimodeMotion

/-!
# Charge concentration in an orthonormal basis of quasimodes

For each vector choose the charge sector carrying the largest probability.
Averaging these maximal probabilities over the basis costs at most the
square root of the triangular return probability and a term proportional
to the mean spectral residual. Neither factor depends on the Hilbert
space dimension or the number of sectors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Probability Mbl.Probability.Packet
open Mbl.LateTime (mean)
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {H U : Matrix K K ℂ} {E : K → ℝ} {T η : ℝ}

/-- Summing the squared norms of the averaged projectors gives the
probability of return averaged with the triangular time density. -/
theorem return_average (hH : H.IsHermitian) (hp : Projective P) (T : ℝ) :
    triangular (returnProb P H) T = ∑ m, hsSq (mean (orbit H (P m)) T) := by
  classical
  have he (m : I) (t : ℝ) :
      joint P (tracial K) (propagator H (-t)) m m = corr H (P m) t := by
    simpa [charge, ite_mul, ite_smul] using
      Block.joint_corr hH hp (fun i => if i = m then 1 else 0) t
  have hc (m : I) : Continuous (corr H (P m)) := by
    rw [funext (corr_eq_cos_sum hH.eigenvectorUnitary.property
      (coords_spectral hH) (hp.positive m).isHermitian)]
    fun_prop
  have hw (m : I) : Continuous (fun t => 2 * (T-t) / T^2 * corr H (P m) t) :=
    Continuous.mul (by fun_prop) (hc m)
  unfold triangular returnProb
  simp_rw [he, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hw i).intervalIntegrable _ _)]
  exact sum_congr rfl fun m _ => Block.triangular_corr hH (hp.positive m).isHermitian T

/-- All diagonal entries can be kept, in any orthonormal basis. -/
theorem diagonals_average (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (T : ℝ) :
    (∑ i, ∑ m, ‖coords U (mean (orbit H (P m)) T) i i‖^2) / (Fintype.card K : ℝ) ≤
      triangular (returnProb P H) T := by
  let A (m : I) := coords U (mean (orbit H (P m)) T)
  have he (m : I) : hsSq (mean (orbit H (P m)) T) =
      (∑ i, ∑ j, ‖A m i j‖^2) / (Fintype.card K : ℝ) := by
    rw [← coords_hsSq hU, hsSq_eq_sum]
    simp only [Complex.normSq_eq_norm_sq, A]
  rw [return_average hH hp]
  simp_rw [he]
  rw [← Finset.sum_div, sum_comm (f := fun m i => ∑ j, ‖A m i j‖^2)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  exact sum_le_sum fun m _ => single_le_sum (f := fun j => ‖A m i j‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

/-- Choose one outcome in each basis vector before summing. The choice
can be arbitrary and the basis need have no spectral properties. -/
theorem diagonal_average (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (f : K → I) (T : ℝ) :
    (∑ i, ‖coords U (mean (orbit H (P (f i))) T) i i‖^2) / (Fintype.card K : ℝ) ≤
      triangular (returnProb P H) T := by
  refine le_trans ?_ (diagonals_average hH hp hU T)
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)
  exact single_le_sum (f := fun m => ‖coords U (mean (orbit H (P m)) T) i i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ (f i))

variable [Nonempty K]

omit [DecidableEq K] in
lemma quasimode_average_bound (x : K → ℝ) {z : ℝ}
    (h : (∑ i, x i ^ 2) / (Fintype.card K : ℝ) ≤ z) :
    (∑ i, x i) / (Fintype.card K : ℝ) ≤ Real.sqrt z := by
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun _ : K => (1:ℝ)) x
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hs
  rw [div_le_iff₀ (by positivity)] at h
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact hs.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))

/-- Mean Euclidean residual for an orthonormal basis with assigned
energy labels. -/
def meanResidual (H U : Matrix K K ℂ) (E : K → ℝ) :=
  (∑ i, size (H *ᵥ U.col i - (E i : ℂ) • U.col i)) / (Fintype.card K : ℝ)

omit [Fintype I] in
theorem quasimode_entry (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (i : K) (e : ℝ) (m : I) (hT : 0 < T) :
    sectorProb P U i m ≤ size (H *ᵥ U.col i - (e : ℂ) • U.col i) * T / 4 +
      ‖coords (propagator H (T/2) * U) (mean (orbit H (P m)) T) i i‖ := by
  let W := propagator H (T/2)
  have hh := quasimode_average hH hp (size_unit (col_unit hU i)) e m hT
  have he (X : Matrix K K ℂ) : coords U (coords W X) = coords (W * U) X := by
    simp only [coords, star_mul, mul_assoc]
  rw [col_elem, col_elem, norm_sub_rev, he] at hh
  exact (Complex.re_le_norm _).trans
    ((norm_le_norm_sub_add _ _).trans (add_le_add hh le_rfl))

theorem quasimode_readout (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (E : K → ℝ) (f : K → I) (hT : 0 < T) :
    (∑ i, sectorProb P U i (f i)) / (Fintype.card K : ℝ) ≤
      meanResidual H U E * T / 4 + Real.sqrt (triangular (returnProb P H) T) := by
  let W := propagator H (T/2)
  have hw : W * U ∈ unitary (Matrix K K ℂ) := (unitary _).mul_mem
    (propagator_unitary hH.isSelfAdjoint _) hU
  let x (i : K) := ‖coords (W * U) (mean (orbit H (P (f i))) T) i i‖
  let r (i : K) := size (H *ᵥ U.col i - (E i : ℂ) • U.col i)
  have hi (i : K) : sectorProb P U i (f i) ≤ r i * T / 4 + x i :=
    quasimode_entry hH hp hU i (E i) (f i) hT
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul] at hs
  refine (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (Fintype.card K : ℝ))).trans ?_
  rw [add_div]
  refine add_le_add (le_of_eq ?_) (quasimode_average_bound x (diagonal_average hH hp hw f T))
  unfold meanResidual r
  ring

variable [Nonempty I]

/-- Average of the largest probability among all left-charge sectors
in each column of U. -/
def meanPeak (P : I → Matrix K K ℂ) (U : Matrix K K ℂ) :=
  (∑ i, univ.sup' univ_nonempty (sectorProb P U i)) / (Fintype.card K : ℝ)

theorem quasimode_mean (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (E : K → ℝ) (hT : 0 < T) :
    meanPeak P U ≤ meanResidual H U E * T / 4 + Real.sqrt (triangular (returnProb P H) T) := by
  choose f _ hf using fun i => exists_mem_eq_sup' univ_nonempty (sectorProb P U i)
  unfold meanPeak
  simp_rw [hf]
  exact quasimode_readout hH hp hU E f hT

/-- A uniform upper bound on all the residuals suffices. The assigned
energy levels may coincide or be arbitrarily close. -/
theorem quasimode_return (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hT : 0 < T)
    (hr : ∀ i, size (H *ᵥ U.col i - (E i : ℂ) • U.col i) ≤ η) :
    meanPeak P U ≤ η * T / 4 + Real.sqrt (triangular (returnProb P H) T) := by
  have hη : meanResidual H U E ≤ η := by
    rw [meanResidual, div_le_iff₀ (by positivity)]
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm η] using
      sum_le_sum (s := univ) fun i _ => hr i
  exact (quasimode_mean hH hp hU E hT).trans (add_le_add
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη hT.le) (by norm_num)) le_rfl)

end Mbl.Counting
