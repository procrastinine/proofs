module

public import Quench.Protocol.Displacement

/-!
# Stationarity of a Gibbs preparation

In the eigenbasis of the prepared state, the preparing generator is
diagonal. Its propagator therefore multiplies each purified column
by a unit scalar. These phases can be kept unchanged through a
later sequence of arbitrary common steps.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace ComplexConjugate

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T S : H →ₗ[ℂ] H}

theorem linearMap_eq_of_inner (h : ∀ x, ⟪x,T x⟫_ℂ = ⟪x,S x⟫_ℂ) : T = S := by
  have hh (x) : ⟪T x,x⟫_ℂ = ⟪S x,x⟫_ℂ := by
    rw [← inner_conj_symm (𝕜 := ℂ) (T x),← inner_conj_symm (𝕜 := ℂ) (S x),h]
  exact LinearMap.ext fun x => ext_inner_right ℂ fun y => by
    rw [inner_map_polarization',inner_map_polarization' S]
    simp only [hh]

variable [FiniteDimensional ℂ H]

theorem evolve_eigen (hT : T.IsSymmetric) (t : ℝ) {x : H} {a : ℝ} (hx : T x = (a:ℂ) • x) :
    evolve hT t x = exp (-I * (a:ℂ) * t) • x := by
  let e := hT.eigenvectorBasis rfl
  apply e.repr.injective
  ext j
  have he := hT.eigenvectorBasis_apply_self_apply rfl x j
  rw [hx] at he
  simp only [OrthonormalBasis.repr_apply_apply,inner_smul_right,
    RCLike.ofReal_eq_complex_ofReal] at he
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,evolve_apply,
    complexEvolution]
  unfold e
  rw [spectralMap_coordinate,inner_smul_right]
  by_cases hu : ⟪e j,x⟫_ℂ = 0
  · rw [hu,mul_zero,mul_zero]
  have hv : (a : ℂ) = hT.eigenvalues rfl j := mul_right_cancel₀ hu he
  rw [hv]
  rfl

variable {ρ σ : Density H} {p : ℝ}

theorem GibbsShift.generator (h : GibbsShift ρ σ T (-1) p) (hT : T.IsSymmetric) :
    ρ.generator T = -σ.logOperator - (Real.log p:ℂ) • LinearMap.id := by
  apply linearMap_eq_of_inner
  intro x
  obtain ⟨e,w,he⟩ := symmetric_form hT
  have hh := h.change x
  rw [he,ofReal_re] at hh
  unfold State.logForm at hh
  rw [State.generator,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,LinearMap.id_apply,inner_sub_right,inner_sub_right,
    inner_neg_right,inner_smul_right,he,State.logOperator,State.logOperator,
    spectralMap_real,spectralMap_real,inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal,hh]
  push_cast
  ring

theorem GibbsShift.eigen (h : GibbsShift ρ σ T (-1) p) (hT : T.IsSymmetric)
    (j : Fin (Module.finrank ℂ H)) :
    ρ.generator T (σ.basis j) =
      ((-Real.log (σ.weight j) - Real.log p : ℝ) : ℂ) • σ.basis j := by
  rw [h.generator hT,LinearMap.sub_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    LinearMap.id_apply,State.logOperator,spectralMap_basis,ofReal_sub,ofReal_neg,
    sub_smul,neg_smul]

variable [Fintype J] {v w : Columns J H}

def ColumnPhases (v w : Columns J H) :=
  ∀ j, ∃ z : ℂ, ‖z‖ = 1 ∧ w j = z • v j

theorem GibbsShift.stationary (h : GibbsShift ρ σ T (-1) p) (hT : T.IsSymmetric)
    (s : ℝ) : ColumnPhases σ.purify (pulse ρ hT s σ.purify) := by
  intro j
  let a := -Real.log (σ.weight j) - Real.log p
  refine ⟨exp (-I * (a:ℂ) * s),by simp [Complex.norm_exp,mul_re],?_⟩
  rw [pulse,move_apply,State.purify_apply,map_smul,evolve_eigen _ _ (h.eigen hT j)]
  exact smul_comm _ _ _

omit [FiniteDimensional ℂ H] in
theorem ColumnPhases.move (h : ColumnPhases v w) (U : H ≃ₗᵢ[ℂ] H) :
    ColumnPhases (move J U v) (move J U w) := by
  intro j
  obtain ⟨z,hz,he⟩ := h j
  exact ⟨z,hz,by rw [move_apply,move_apply,he,map_smul]⟩

theorem ColumnPhases.pulse (h : ColumnPhases v w) (ρ : Density H) (hT : T.IsSymmetric) (t : ℝ) :
    ColumnPhases (pulse ρ hT t v) (pulse ρ hT t w) := h.move _

end Quench.Protocol
end
