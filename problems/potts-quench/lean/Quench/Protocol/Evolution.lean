module

public import Quench.Protocol.Transport

/-!
# Finite Hamiltonian evolution

For a symmetric linear map the spectral theorem constructs the
unitary group at every real time. The same finite spectral sum
makes sense at complex durations.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : OrthonormalBasis J ℂ H) (z w : J → ℂ)

theorem spectralMap_coordinate (x : H) (j : J) :
    ⟪e j,spectralMap e z x⟫_ℂ = z j * ⟪e j,x⟫_ℂ := by
  classical
  simp [spectralMap_inner,e.inner_eq_ite]

theorem spectralMap_mul (x : H) :
    spectralMap e z (spectralMap e w x) = spectralMap e (fun j => z j * w j) x := by
  rw [spectralMap_apply,spectralMap_apply e (fun j => z j * w j)]
  simp only [spectralMap_coordinate,mul_assoc]

theorem spectralMap_one (x : H) : spectralMap e (fun _ => 1) x = x := by
  rw [spectralMap_apply]
  simpa [OrthonormalBasis.repr_apply_apply] using e.sum_repr x

theorem spectralMap_norm (h : ∀ j, ‖z j‖ = 1) (x : H) :
    ‖spectralMap e z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← e.sum_sq_norm_inner_right,← e.sum_sq_norm_inner_right x]
  simp only [spectralMap_coordinate,norm_mul,h,one_mul]

def phase (a : J → ℝ) (s : ℂ) (j : J) := exp (-I * (a j:ℂ) * s)

omit [Fintype J] in
theorem phase_norm (a : J → ℝ) (t : ℝ) (j : J) : ‖phase a t j‖ = 1 := by
  simp [phase,Complex.norm_exp,mul_re]

omit [Fintype J] in
theorem phase_add (a : J → ℝ) (s t : ℂ) (j : J) :
    phase a (s+t) j = phase a s j * phase a t j := by
  rw [phase,mul_add,exp_add]; rfl

omit [Fintype J] in
theorem phase_zero (a : J → ℝ) (j : J) : phase a 0 j = 1 := by simp [phase]

theorem phase_inverse (a : J → ℝ) (s t : ℂ) (h : s+t = 0) (x : H) :
    spectralMap e (phase a s) (spectralMap e (phase a t) x) = x := by
  simp only [spectralMap_mul,← phase_add,h,phase_zero,spectralMap_one]

def phaseEvolution (a : J → ℝ) (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toLinearMap := spectralMap e (phase a t)
  invFun := spectralMap e (phase a (-t))
  left_inv x := phase_inverse e a (-t) t (neg_add_cancel _) x
  right_inv x := phase_inverse e a t (-t) (add_neg_cancel _) x
  norm_map' := spectralMap_norm e _ (phase_norm _ _)

variable [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)

theorem spectral_representation :
    T = spectralMap (hT.eigenvectorBasis rfl) (fun j => hT.eigenvalues rfl j) := by
  refine (hT.eigenvectorBasis rfl).toBasis.ext fun j => ?_
  simp only [OrthonormalBasis.coe_toBasis]
  rw [spectralMap_basis,hT.apply_eigenvectorBasis,RCLike.ofReal_eq_complex_ofReal]

def complexEvolution (s : ℂ) :=
  spectralMap (hT.eigenvectorBasis rfl) (phase (hT.eigenvalues rfl) s)

def evolve (t : ℝ) := phaseEvolution (hT.eigenvectorBasis rfl) (hT.eigenvalues rfl) t

theorem evolve_apply (t : ℝ) (x : H) : evolve hT t x = complexEvolution hT t x := rfl

theorem evolve_zero (x : H) : evolve hT 0 x = x := by
  rw [evolve_apply,complexEvolution,ofReal_zero,funext (phase_zero _),spectralMap_one]

theorem evolve_add (s t : ℝ) (x : H) :
    evolve hT (s+t) x = evolve hT s (evolve hT t x) := by
  simp only [evolve_apply,complexEvolution,spectralMap_mul,ofReal_add]
  exact congrArg (fun z => spectralMap _ z x) (funext (phase_add _ _ _))

theorem evolve_commute (t : ℝ) : Function.Commute T (evolve hT t) := by
  intro x
  have hv := spectral_representation hT
  generalize he : evolve hT t = U
  rw [hv,← he,evolve_apply,evolve_apply,complexEvolution,spectralMap_mul,spectralMap_mul]
  exact congrArg (fun z => spectralMap _ z x) (funext fun _ => mul_comm _ _)

end Quench.Protocol
end
