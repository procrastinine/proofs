module

public import Quench.Protocol.Mixture
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Constructing a density from a finite list of columns

Diagonalize the positive sum of outer products. This realizes both
a finite probabilistic mixture and the left density of a purified
state. No full-rank assumption is made on the result.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

abbrev Density (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  State (Fin (Module.finrank ℂ H)) H

namespace State

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]

theorem of_quadratic {q : H → ℝ} (T : H →ₗ[ℂ] H)
    (ht : ∀ x, ⟪x,T x⟫_ℂ = (q x : ℂ)) (hp : ∀ x, 0 ≤ q x)
    (hm : ∀ e : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H, ∑ j, q (e j) = 1) :
    ∃ ρ : Density H, ∀ x, ρ.diagonal x = q x := by
  have hs : T.IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]
    intro x
    rw [inner_conj_symm,← inner_conj_symm (𝕜 := ℂ) (T x) x,ht,Complex.conj_ofReal]
  let e := hs.eigenvectorBasis rfl
  refine ⟨⟨e,fun j => q (e j),fun _ => hp _,hm e⟩,fun x => ?_⟩
  have he (j) : ⟪e j,T x⟫_ℂ = (q (e j) : ℂ) * ⟪e j,x⟫_ℂ := by
    have hh := ht (e j)
    unfold e at hh ⊢
    rw [hs.apply_eigenvectorBasis rfl,inner_smul_right,
      OrthonormalBasis.inner_eq_ite,ite_eq_left rfl,mul_one] at hh
    rw [← OrthonormalBasis.repr_apply_apply,hs.eigenvectorBasis_apply_self_apply,
      OrthonormalBasis.repr_apply_apply,hh]
  apply Complex.ofReal_injective
  change ((∑ j, q (e j) * ‖⟪x,e j⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = _
  rw [← ht x,← e.sum_inner_mul_inner x,ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he,mul_left_comm,← inner_conj_symm (𝕜 := ℂ) (e j) x,Complex.mul_conj',
    ofReal_mul,ofReal_pow]

variable [Fintype K]

theorem of_frame (w : K → ℝ) (v : K → H) (hw : ∀ k, 0 ≤ w k)
    (hm : ∑ k, w k * ‖v k‖^2 = 1) :
    ∃ ρ : Density H, ∀ x, ρ.diagonal x = ∑ k, w k * ‖⟪x,v k⟫_ℂ‖^2 := by
  let T := ∑ k, (w k : ℂ) • (InnerProductSpace.rankOne ℂ (v k) (v k)).toLinearMap
  refine of_quadratic (q := fun x => ∑ k, w k * ‖⟪x,v k⟫_ℂ‖^2) T ?_
    (fun x => Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)) ?_
  · intro x
    unfold T
    rw [LinearMap.sum_apply,inner_sum,ofReal_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [LinearMap.smul_apply,inner_smul_right,ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply,inner_smul_right,← inner_conj_symm (𝕜 := ℂ) (v k) x,
      Complex.conj_mul',ofReal_mul,ofReal_pow]
  intro e
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,e.sum_sq_norm_inner_right,hm]

theorem mixture_exists (p : K → ℝ) (A : K → Density H) (hp : ∀ k, 0 ≤ p k)
    (hs : ∑ k, p k = 1) : ∃ σ, Mixture σ p A := by
  let w := fun t : K × Fin (Module.finrank ℂ H) => p t.1 * (A t.1).weight t.2
  let v := fun t : K × Fin (Module.finrank ℂ H) => (A t.1).basis t.2
  have hw : ∀ t, 0 ≤ w t := fun t => mul_nonneg (hp _) ((A t.1).nonnegative _)
  have hm : ∑ t, w t * ‖v t‖^2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w,v,OrthonormalBasis.norm_eq_one,one_pow,mul_one,← Finset.mul_sum,mass,hs]
  obtain ⟨σ,hσ⟩ := of_frame w v hw hm
  refine ⟨σ,hp,hs,fun x => ?_⟩
  rw [hσ,Fintype.sum_prod_type]
  simp only [w,v,diagonal,mul_assoc,Finset.mul_sum]

end State

end Quench.Protocol
end
