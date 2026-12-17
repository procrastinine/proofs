import Kpz.ModeExclusion.SlabLimit

/-!
# Weak projections onto a family of scalar tests

A limiting covariance on a subspace of marks extends to a vector by
the Riesz representation theorem. The convergence of pairings against
all tests follows by density whenever the observations stay bounded.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WeakAt (A : ℕ → H) (J : ℕ → E →ₗᵢ[ℝ] H) (B y : E) : Prop :=
  Tendsto (fun t => ⟪A t,J t y⟫) atTop (𝓝 ⟪B,y⟫)

variable {A : ℕ → H} {J : ℕ → E →ₗᵢ[ℝ] H} {B : E} {M : ℝ}

theorem weak_closed (hA : ∀ t, 0 < t → ‖A t‖ ≤ M) (J : ℕ → E →ₗᵢ[ℝ] H) (B : E) :
    IsClosed {y | WeakAt A J B y} := by
  rw [← closure_subset_iff_isClosed]
  intro y hy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hM : 0 ≤ M := (norm_nonneg _).trans (hA 1 zero_lt_one)
  have hp : 0 < M + ‖B‖ + 1 := by positivity
  obtain ⟨z,hz,hd⟩ := Metric.mem_closure_iff.mp hy (ε/2/(M+‖B‖+1)) (by positivity)
  rw [dist_eq_norm,lt_div_iff₀ hp] at hd
  change WeakAt A J B z at hz
  filter_upwards [eventually_gt_atTop (0:ℕ),Metric.tendsto_nhds.mp hz (ε/2) (by positivity)]
    with t ht he
  rw [Real.dist_eq] at he ⊢
  have h₁ : |⟪A t,J t y⟫ - ⟪A t,J t z⟫| ≤ M * ‖y-z‖ := by
    rw [← inner_sub_right,← map_sub]
    exact (abs_real_inner_le_norm _ _).trans (by rw [(J t).norm_map]; gcongr; exact hA t ht)
  have h₂ : |⟪B,y⟫ - ⟪B,z⟫| ≤ ‖B‖ * ‖y-z‖ := by
    rw [← inner_sub_right]
    exact abs_real_inner_le_norm _ _
  rw [abs_lt] at he ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith [norm_nonneg (y-z)]

theorem weak_dense (hA : ∀ t, 0 < t → ‖A t‖ ≤ M) {S : Set E} (hS : Dense S)
    (h : ∀ y ∈ S, WeakAt A J B y) (y : E) :
    WeakAt A J B y :=
  closure_minimal (show S ⊆ {z | WeakAt A J B z} from fun z hz => h z hz)
    (weak_closed hA J B) (hS y)

/-- A single nonzero limiting covariance ensures a nonzero Riesz vector.
The bounds and linearity of the covariance follow from the observations. -/
theorem weak_repr [CompleteSpace E] (hA : ∀ t, 0 < t → ‖A t‖ ≤ M)
    (J : ℕ → E →ₗᵢ[ℝ] H) (S : Submodule ℝ E) (C : S → ℝ)
    (h : ∀ y : S, Tendsto (fun t => ⟪A t,J t (y:E)⟫) atTop (𝓝 (C y)))
    (hC : ∃ y, C y ≠ 0) :
    ∃ ψ : E, ψ ≠ 0 ∧ ∀ y : S, C y = ⟪ψ,(y:E)⟫ := by
  let f : S →ₗ[ℝ] ℝ := {
    toFun := C
    map_add' := fun x y => tendsto_nhds_unique (h (x+y))
      (by simpa only [Submodule.coe_add,map_add,inner_add_right] using (h x).add (h y))
    map_smul' := fun c x => tendsto_nhds_unique (h (c • x))
      (by simpa only [Submodule.coe_smul_of_tower,map_smul,real_inner_smul_right,
        RingHom.id_apply,smul_eq_mul] using (h x).const_mul c) }
  have hb (y : S) : ‖f y‖ ≤ M * ‖y‖ := by
    refine le_of_tendsto (h y).norm ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (by
      rw [(J t).norm_map]
      exact mul_le_mul_of_nonneg_right (hA _ ht) (norm_nonneg _))
  obtain ⟨g,hg,-⟩ := exists_extension_norm_eq S (f.mkContinuous M hb)
  let ψ := (InnerProductSpace.toDual ℝ E).symm g
  have he (y : S) : C y = ⟪ψ,(y:E)⟫ := by
    rw [show ⟪ψ,(y:E)⟫ = g (y:E) from InnerProductSpace.toDual_symm_apply,hg]
    rfl
  refine ⟨ψ,?_,he⟩
  intro hz
  obtain ⟨y,hy⟩ := hC
  exact hy (by rw [he,hz,inner_zero_left])

end Kpz.ModeExclusion
