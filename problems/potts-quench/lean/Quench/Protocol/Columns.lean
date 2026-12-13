module

public import Quench.Protocol.EvolutionDeriv

/-!
# Unitary evolution of purifications

Weighting the eigenvectors of a state by square roots of their
probabilities gives a unit vector of columns. A change of the left
basis acts on all columns by the same unitary. Its overlap with the
original vector is the thermal echo.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {J H : Type*} [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def move (J : Type*) [Fintype J] (U : H ≃ₗᵢ[ℂ] H) : Columns J H ≃ₗᵢ[ℂ] Columns J H where
  toFun v := WithLp.toLp 2 (fun j => U (v j))
  invFun v := WithLp.toLp 2 (fun j => U.symm (v j))
  left_inv v := by ext; simp
  right_inv v := by ext; simp
  map_add' v w := by ext; simp
  map_smul' z v := by ext; simp
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2]

theorem move_apply (U : H ≃ₗᵢ[ℂ] H) (v : Columns J H) (j : J) :
    move J U v j = U (v j) := rfl

theorem move_trans (U V : H ≃ₗᵢ[ℂ] H) (v : Columns J H) :
    move J (U.trans V) v = move J V (move J U v) := rfl

theorem leftAction_apply (T : H →ₗ[ℂ] H) (v : Columns J H) (j : J) :
    leftAction J T v j = T (v j) := rfl

theorem leftAction_symmetric (J : Type*) [Fintype J] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric) :
    (leftAction J T).IsSymmetric := by
  intro v w
  simp only [PiLp.inner_apply,leftAction_apply,hT _ _]

namespace State

variable (σ : State J H)

def purify : Columns J H :=
  WithLp.toLp 2 (fun j => (Real.sqrt (σ.weight j):ℂ) • σ.basis j)

theorem purify_apply (j : J) :
    σ.purify j = (Real.sqrt (σ.weight j):ℂ) • σ.basis j := rfl

theorem purify_norm : ‖σ.purify‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [PiLp.norm_sq_eq_of_L2,purify_apply,norm_smul,Real.sq_sqrt (σ.nonnegative _),σ.mass]

theorem purify_diagonal (x : H) : ∑ j, ‖⟪x,σ.purify j⟫_ℂ‖^2 = σ.diagonal x := by
  simp only [diagonal,purify_apply,inner_smul_right,norm_mul,mul_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (σ.nonnegative _)]

theorem purify_echo (U : H ≃ₗᵢ[ℂ] H) :
    ⟪σ.purify,move J U σ.purify⟫_ℂ = σ.echo U := by
  rw [PiLp.inner_apply,echo]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [move_apply,purify_apply,map_smul,inner_smul_left,inner_smul_right,conj_ofReal,
    ← mul_assoc,← sq,← ofReal_pow,Real.sq_sqrt (σ.nonnegative _)]

theorem purify_evolve (U : H ≃ₗᵢ[ℂ] H) : (σ.evolve U).purify = move J U σ.purify := by
  ext j
  simp only [move_apply,purify_apply,evolve,map_smul,OrthonormalBasis.map_apply]

theorem evolve_diagonal (U : H ≃ₗᵢ[ℂ] H) (x : H) :
    (σ.evolve U).diagonal x = σ.diagonal (U.symm x) := by
  simp only [evolve,diagonal,OrthonormalBasis.map_apply,U.symm.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]

end State

variable [FiniteDimensional ℂ H]

theorem purify_relative (ρ σ : Density H) :
    ((columnReduction _ ρ).state σ.purify).relative ρ = σ.relative ρ := by
  apply State.relative_eq_of_diagonal
  intro x
  simpa [σ.purify_norm,σ.purify_diagonal] using columnReduction_diagonal ρ σ.purify x

theorem move_diagonal (ρ : Density H) (U : H ≃ₗᵢ[ℂ] H)
    {v : Columns J H} (hv : ‖v‖ = 1) (x : H) :
    ((columnReduction J ρ).state (move J U v)).diagonal x =
      (((columnReduction J ρ).state v).evolve U).diagonal x := by
  have hl := columnReduction_diagonal ρ (move J U v) x
  have hr := columnReduction_diagonal ρ v (U.symm x)
  rw [State.evolve_diagonal]
  simpa only [LinearIsometryEquiv.norm_map,hv,one_pow,one_mul,move_apply,
    U.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm] using hl.trans
      ((Finset.sum_congr rfl fun j _ => by
        rw [move_apply,U.symm.inner_map_eq_flip,LinearIsometryEquiv.symm_symm]).trans hr.symm)

end Quench.Protocol
end
