module

public import Squeezing.GraphEnergyMeanMeasurement

@[expose] public section

/-!
# Shifting Pauli fields after a one-site measurement

A change of the fields at every other site captures a whole row of
the covariance matrix. The measured site itself contributes a bounded
error because its magnetization and variance are bounded.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {σ ρ : Op N} {A B : Single} {i j : Fin N}

theorem mean_norm (d : Density σ) (H : Op N) : |mean σ H| ≤ ‖H‖ := by
  rw [d.diagonal]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (QuarticThermal.Distance.norm_bound H _ (d.basis.norm_eq_one i))
      (d.p_nonneg i)
  simpa only [abs_mul,abs_of_nonneg (d.p_nonneg _),←Finset.sum_mul,d.sum_p,one_mul] using hs

theorem mean_zero (σ : Op N) : mean σ 0 = 0 := by
  simp [mean,basisTrace]

theorem zero_symm (N : ℕ) : (0:Op N).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(0:Op N) x,y⟫_ℂ = ⟪x,(0:Op N) y⟫_ℂ
  simp

theorem sum_symm {ι : Type*} [Fintype ι] {F : ι → Op N}
    (h : ∀ i, (F i).toLinearMap.IsSymmetric) :
    (∑ i, F i).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(∑ i, F i) x,y⟫_ℂ = ⟪x,(∑ i, F i) y⟫_ℂ
  rw [sum_apply,sum_apply,sum_inner,inner_sum]
  exact Finset.sum_congr rfl fun i _ => h i x y

def mag (σ : Op N) (A : Single) (i : Fin N) := mean σ (localOp A i)

def magSq (σ : Op N) (i : Fin N) := mag σ X i ^ 2 + mag σ Y i ^ 2 + mag σ Z i ^ 2

def intensity (σ : Op N) := ∑ i, magSq σ i

theorem mag_sq (d : Density σ) (ha : Axis A) (i : Fin N) : mag σ A i ^ 2 ≤ 1 := by
  have hh := (mean_norm d (localOp A i)).trans (ha.norm _)
  rw [←sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hh

theorem magSq_nonneg (σ : Op N) (i : Fin N) : 0 ≤ magSq σ i := by
  unfold magSq
  positivity

theorem magSq_le (d : Density σ) (i : Fin N) : magSq σ i ≤ 3 := by
  unfold magSq
  linarith only [mag_sq d x_axis i,mag_sq d y_axis i,mag_sq d z_axis i]

theorem intensity_nonneg (σ : Op N) : 0 ≤ intensity σ :=
  Finset.sum_nonneg fun i _ => magSq_nonneg _ i

theorem intensity_le (d : Density σ) : intensity σ ≤ 3*N := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => magSq_le d i
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm,
    intensity] using hs

def covariance (σ : Op N) (A : Single) (i j : Fin N) :=
  cov σ (localOp A i) (localOp A j)

theorem diagonal_cov (d : Density σ) (ha : Axis A) (i : Fin N) :
    covariance σ A i i ^ 2 ≤ 1 := by
  unfold covariance cov
  rw [ha.square,mean_one d.trace,←sq]
  change (1-mag σ A i^2)^2 ≤ 1
  exact pow_le_one₀ (sub_nonneg.mpr (mag_sq d ha i)) (sub_le_self _ (sq_nonneg _))

def prediction (σ : Op N) (A : Single) (i j : Fin N) (B : Single) (s : ℝ) :=
  line (localOp B j) (mag σ B j + s*cov σ (localOp A i) (localOp B j))

def trial (σ : Op N) (A : Single) (i j : Fin N) (s : ℝ) : Op N :=
  if j=i then 0 else prediction σ A i j X s + prediction σ A i j Y s + prediction σ A i j Z s

theorem trial_symm (σ : Op N) (A : Single) (i j : Fin N) (s : ℝ) :
    (trial σ A i j s).toLinearMap.IsSymmetric := by
  unfold trial
  split_ifs
  · exact zero_symm N
  exact ((line_symm (x_axis.pauli j).1 _).add (line_symm (y_axis.pauli j).1 _)).add
    (line_symm (z_axis.pauli j).1 _)

theorem trial_le (d : Density ρ) (σ : Op N) (A : Single) (i j : Fin N) (s : ℝ) :
    mean ρ (trial σ A i j s) ≤ magSq ρ j := by
  unfold trial
  split_ifs
  · rw [mean_zero]
    exact magSq_nonneg _ _
  rw [mean_add,mean_add]
  exact add_le_add (add_le_add (line_le d _ _) (line_le d _ _)) (line_le d _ _)

theorem prediction_gain (d : Density σ) (ha : Axis A) (hij : i ≠ j) (B : Single) :
    mean σ (pinch (halfProject (localOp A i)) (prediction σ A i j B 1)
      (prediction σ A i j B (-1))) =
      mag σ B j ^ 2 + cov σ (localOp A i) (localOp B j) ^ 2 := by
  rw [prediction,prediction,one_mul,neg_one_mul,←sub_eq_add_neg]
  exact gain d (ha.square i) (site_commute A B i j hij)

theorem trial_gain (d : Density σ) (ha : Axis A) (i j : Fin N) :
    magSq σ j + covariance σ A i j ^ 2 ≤
      mean σ (pinch (halfProject (localOp A i)) (trial σ A i j 1) (trial σ A i j (-1))) +
        (if j=i then 4 else 0) := by
  by_cases hij : j=i
  · subst j
    simp only [trial,ite_true,pinch,mul_zero,zero_mul,add_zero,mean_zero,zero_add]
    linarith only [magSq_le d i,diagonal_cov d ha i]
  rw [trial,trial,ite_eq_right hij,ite_eq_right hij,ite_eq_right hij,pinch_add,pinch_add,mean_add,mean_add,
    prediction_gain d ha (Ne.symm hij),prediction_gain d ha (Ne.symm hij),
    prediction_gain d ha (Ne.symm hij)]
  unfold magSq covariance
  have hx := sq_nonneg (cov σ (localOp A i) (localOp X j))
  have hy := sq_nonneg (cov σ (localOp A i) (localOp Y j))
  have hz := sq_nonneg (cov σ (localOp A i) (localOp Z j))
  rcases ha with rfl|rfl|rfl <;> linarith only [hx,hy,hz]

def fields (σ : Op N) (A : Single) (i : Fin N) (s : ℝ) := ∑ j, trial σ A i j s

theorem fields_symm (σ : Op N) (A : Single) (i : Fin N) (s : ℝ) :
    (fields σ A i s).toLinearMap.IsSymmetric :=
  sum_symm fun j => trial_symm σ A i j s

theorem fields_le (d : Density ρ) (σ : Op N) (A : Single) (i : Fin N) (s : ℝ) :
    mean ρ (fields σ A i s) ≤ intensity ρ := by
  rw [fields,mean_sum]
  exact Finset.sum_le_sum fun j _ => trial_le d σ A i j s

theorem fields_gain (d : Density σ) (ha : Axis A) (i : Fin N) :
    intensity σ + ∑ j, covariance σ A i j ^ 2 ≤
      mean σ (pinch (halfProject (localOp A i)) (fields σ A i 1) (fields σ A i (-1))) + 4 := by
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun j _ => trial_gain d ha i j
  rw [fields,fields,pinch_sum,mean_sum]
  simpa only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,intensity] using hs

end Squeezing.GraphEnergy.MeanField
