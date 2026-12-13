module

public import Quench.Protocol.Coherence

/-!
# Field expectations in a purified state

A symmetric field has a real diagonal quadratic form in an
orthonormal eigenbasis. The mean of any such form is a weighted sum
of the diagonal readings of a state. This identifies the expectation
in the column representation with that of its normalized left state.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {J K H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype J] [Fintype K]

def spectralForm (e : OrthonormalBasis K ℂ H) (w : K → ℝ) (x : H) :=
  ∑ k, w k * ‖⟪x,e k⟫_ℂ‖^2

theorem symmetric_form [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} (ht : T.IsSymmetric) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (w : Fin (Module.finrank ℂ H) → ℝ), ∀ x, ⟪x,T x⟫_ℂ = (spectralForm e w x : ℂ) := by
  let e := ht.eigenvectorBasis rfl
  let w := ht.eigenvalues rfl
  refine ⟨e,w,fun x => ?_⟩
  have he (j) : ⟪e j,T x⟫_ℂ = (w j:ℂ) * ⟪e j,x⟫_ℂ := by
    rw [← e.repr_apply_apply]
    simpa [e,w,RCLike.ofReal_eq_complex_ofReal,OrthonormalBasis.repr_apply_apply] using
      ht.eigenvectorBasis_apply_self_apply rfl x j
  rw [← e.sum_inner_mul_inner x,spectralForm,ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he,mul_left_comm,← inner_conj_symm (𝕜 := ℂ) (e j) x,Complex.mul_conj',
    ofReal_mul,ofReal_pow]

namespace State

variable (ρ σ : State J H)

def mean (f : H → ℝ) := ∑ j, ρ.weight j * f (ρ.basis j)

def expect (T : H →ₗ[ℂ] H) := ρ.mean (fun x => (⟪x,T x⟫_ℂ).re)

def logForm := spectralForm ρ.basis (fun j => Real.log (ρ.weight j))

theorem mean_spectral (e : OrthonormalBasis K ℂ H) (w : K → ℝ) :
    ρ.mean (spectralForm e w) = ∑ k, w k * ρ.diagonal (e k) := by
  simp only [mean,spectralForm,diagonal,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_inner_symm,mul_left_comm]

theorem mean_norm_sq : ρ.mean (fun x => ‖x‖^2) = 1 := by
  simp [mean,ρ.mass]

theorem mean_logForm : ρ.mean σ.logForm = ρ.logMean σ := by
  rw [logForm,ρ.mean_spectral]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem expect_of_form {T : H →ₗ[ℂ] H} {e : OrthonormalBasis K ℂ H} {w : K → ℝ}
    (h : ∀ x, ⟪x,T x⟫_ℂ = (spectralForm e w x : ℂ)) :
    ρ.expect T = ∑ k, w k * ρ.diagonal (e k) := by
  rw [expect,← ρ.mean_spectral]
  simp only [h,ofReal_re]

end State

def leftAction (K : Type*) [Fintype K] (T : H →ₗ[ℂ] H) : Columns K H →ₗ[ℂ] Columns K H where
  toFun v := WithLp.toLp 2 (fun k => T (v k))
  map_add' v w := by ext k; simp
  map_smul' z v := by ext k; simp

theorem column_expectation [FiniteDimensional ℂ H] (ρ : Density H) (v : Columns K H)
    {T : H →ₗ[ℂ] H} (ht : T.IsSymmetric) :
    ⟪v,leftAction K T v⟫_ℂ =
      ((‖v‖^2 * ((columnReduction K ρ).state v).expect T : ℝ) : ℂ) := by
  obtain ⟨e,w,h⟩ := symmetric_form ht
  rw [PiLp.inner_apply,State.expect_of_form _ h,Finset.mul_sum]
  have he (j) : ‖v‖^2 * (w j * ((columnReduction K ρ).state v).diagonal (e j)) =
      w j * ∑ k, ‖⟪e j,v k⟫_ℂ‖^2 := by
    rw [mul_left_comm,columnReduction_diagonal]
  simp only [he,Finset.mul_sum,ofReal_sum,leftAction,LinearMap.coe_mk,AddHom.coe_mk,
    PiLp.toLp_apply,h,spectralForm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [norm_inner_symm]

theorem entropyEstimate_of_expectation [FiniteDimensional ℂ H] (ρ : Density H)
    {T : H →ₗ[ℂ] H} {C b : ℝ} (ht : T.IsSymmetric)
    (he : ∀ σ : Density H, |σ.expect T| ≤ C * (1 + σ.relative ρ)^b) :
    EntropyEstimate (columnReduction K ρ) ρ (leftAction K T) C b := by
  intro v
  rw [norm_inner_symm,column_expectation ρ v ht,norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (sq_nonneg _),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (he _) (sq_nonneg _)

end Quench.Protocol
end
