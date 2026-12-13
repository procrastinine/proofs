module

public import Squeezing.SpinWaveDecision
public import Squeezing.WaveLocalizationPair

@[expose] public section

/-!
# Cosine and sine propagation in the basis of normal modes
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology
open WaveLocalization WaveLocalization.Pair
open scoped InnerProductSpace
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {C L : Operator ι} {K γ m q t : ℝ}


/-- A real diagonal multiplier. -/
def mulBy (f : ι → ℝ) : Operator ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => f i * v i)
      map_add' := by intro u v; ext i; exact mul_add _ _ _
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro i
        exact mul_left_comm _ _ _ }

@[simp] theorem mulBy_apply (f : ι → ℝ) (u : Vectors ι) (i : ι) :
    mulBy f u i = f i * u i := rfl

theorem mulBy_symm (f : ι → ℝ) (u v : Vectors ι) :
    ⟪mulBy f u, v⟫_ℝ = ⟪u, mulBy f v⟫_ℝ := by
  simp only [PiLp.inner_apply,mulBy_apply,Real.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem norm_sq (u : Vectors ι) : ‖u‖^2 = ∑ i, u i ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

theorem mulBy_bound (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) (u : Vectors ι) :
    ‖mulBy f u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq,norm_sq]
  apply Finset.sum_le_sum
  intro i _
  rw [mulBy_apply,mul_pow]
  have hi := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  rw [sq_abs,one_pow] at hi
  exact mul_le_of_le_one_left (sq_nonneg _) hi

theorem norm_sinc (ω : ι → ℝ) (v : Vectors ι) (t : ℝ) :
    ‖mulBy (fun i => sinc (t*ω i)) v‖^2 = remaining (fun i => v i) ω t := by
  simp only [norm_sq,mulBy_apply,mul_pow,remaining]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem hasDerivAt_mulBy {f : ℝ → ι → ℝ} {d : ι → ℝ}
    (hf : ∀ i, HasDerivAt (fun s => f s i) (d i) t) (v : Vectors ι) :
    HasDerivAt (fun s => mulBy (f s) v) (mulBy d v) t := by
  have h : HasDerivAt (fun s i => f s i * v i) (fun i => d i * v i) t :=
    hasDerivAt_pi.mpr (fun i => (hf i).mul_const _)
  let A := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap
  exact A.hasFDerivAt.comp_hasDerivAt t h

theorem hasDerivAt_sine (w t : ℝ) :
    HasDerivAt (fun s => s*sinc (s*w)) (cos (t*w)) t := by
  by_cases hw : w = 0
  · simpa [hw] using hasDerivAt_id' t
  have he : (fun s => s*sinc (s*w)) = fun s => sin (s*w)/w := by
    funext s
    by_cases hs : s = 0
    · simp [hs]
    rw [sinc_of_ne_zero (mul_ne_zero hs hw)]
    field_simp
  rw [he]
  convert (((hasDerivAt_id' t).mul_const w).sin.div_const w) using 1
  simp [hw]

theorem hasDerivAt_cosine (w t : ℝ) :
    HasDerivAt (fun s => cos (s*w)) (-(w^2*(t*sinc (t*w)))) t := by
  convert ((hasDerivAt_id' t).mul_const w).cos using 1
  by_cases h : t*w = 0
  · rcases mul_eq_zero.mp h with ht|hw <;> simp [*]
  rw [sinc_of_ne_zero h]
  have ht := left_ne_zero_of_mul h
  have hw := right_ne_zero_of_mul h
  field_simp

end Squeezing.SpinWave
