import Kpz.Yangian.QuadraticPencil

/-!
# Lifting a kernel from the limit of a quadratic family

A loss of kernel dimension near zero would produce a new direction in
the ranges. A unit vector in a fixed complement of the limiting range
detects this change. Compactness then gives a nonzero limiting vector
outside the range at zero.
-/

noncomputable section

open Filter LinearMap Topology

namespace Kpz.Yangian.QuadraticFamily

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {D : ℝ → E →ₗ[ℂ] F}

def ClosedLimit (D : ℝ → E →ₗ[ℂ] F) : Prop :=
  ∀ (t : ℕ → ℝ) (x : ℕ → E) (z : F), (∀ n, 0 < t n) →
    Tendsto t atTop (𝓝 0) → Tendsto (fun n => D (t n) (x n)) atTop (𝓝 z) →
      z ∈ LinearMap.range (D 0)

lemma projected {K : Submodule ℂ F} (hK : IsCompl (LinearMap.range (D 0)) K)
    (h0 : ¬ Function.Injective (D 0)) {t : ℝ} (h : Function.Injective (D t)) :
    ∃ x, D t x ∈ K ∧ ‖D t x‖ = 1 := by
  let L := ((LinearMap.range (D 0)).projectionOnto K hK).comp (D t)
  have hpos : 0 < Module.finrank ℂ (LinearMap.ker (D 0)) := by
    rw [← ker_eq_bot,ker_eq_bot'] at h0
    push Not at h0
    obtain ⟨x,hx,hne⟩ := h0
    have : Nontrivial (LinearMap.ker (D 0)) :=
      ⟨⟨⟨x,hx⟩,0,fun he => hne (congrArg Subtype.val he)⟩⟩
    exact Module.finrank_pos
  have hlt : Module.finrank ℂ (LinearMap.range (D 0)) < Module.finrank ℂ E := by
    rw [← (D 0).finrank_range_add_finrank_ker]
    exact Nat.lt_add_of_pos_right hpos
  have hx : L.ker ≠ ⊥ := ker_ne_bot_of_finrank_lt hlt
  rw [Ne,ker_eq_bot'] at hx
  push Not at hx
  obtain ⟨x,hx,hne⟩ := hx
  have hr : D t x ∈ K := (Submodule.projectionOnto_apply_eq_zero_iff hK).mp hx
  have hnx := norm_ne_zero_iff.mpr (show D t x ≠ 0 from
    fun e => hne (h (e.trans (map_zero (D t)).symm)))
  refine ⟨((‖D t x‖:ℂ)⁻¹) • x,?_,?_⟩
  · rw [map_smul]
    exact K.smul_mem _ hr
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ hnx]

/-- Every parameter has a nonzero solution if zero does and the limiting
range captures every convergent sequence of outputs. -/
theorem singular (h : QuadraticFamily D) (h0 : ¬ Function.Injective (D 0))
    (hc : ClosedLimit D) (p : ℝ) : ¬ Function.Injective (D p) := by
  intro hp
  let r := fun n : ℕ => 1 / ((n:ℝ) + 1)
  have hr : Function.Injective r := by
    intro m n e
    simp only [r,one_div,inv_inj,add_left_inj] at e
    exact_mod_cast e
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi := (hr.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (h.cofinite_injective p hp)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hi
  obtain ⟨K,hK⟩ := (LinearMap.range (D 0)).exists_isCompl
  choose x hx hx' using fun n : ℕ => projected hK h0 (hN (n+N) (by omega))
  let t := fun n : ℕ => r (n+N)
  let w := fun n => D (t n) (x n)
  have hw (n) : w n ∈ Metric.sphere (0:F) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact hx' n
  obtain ⟨z,hz,φ,hφ,hl⟩ := (isCompact_sphere (0:F) 1).tendsto_subseq hw
  have hmem : z ∈ K := K.isClosed_of_finiteDimensional.mem_of_tendsto hl (.of_forall fun n => hx (φ n))
  have ht' : Tendsto t atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  have him := hc (t ∘ φ) (x ∘ φ) z (by intro n; dsimp [t,r]; positivity)
    (ht'.comp hφ.tendsto_atTop) hl
  have he := Submodule.disjoint_def.mp hK.disjoint z him hmem
  simp [he] at hz

theorem has_kernel (h : QuadraticFamily D) {x₀ : E} (hne : x₀ ≠ 0) (hx : D 0 x₀ = 0)
    (hc : ClosedLimit D) (p : ℝ) : ∃ x, D p x = 0 ∧ x ≠ 0 := by
  have hi := h.singular (fun he => hne (he (hx.trans (map_zero (D 0)).symm))) hc p
  rw [← ker_eq_bot,ker_eq_bot'] at hi
  push Not at hi
  exact hi

end Kpz.Yangian.QuadraticFamily
