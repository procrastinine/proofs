import Kpz.ModeExclusion.Probes
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Orbits of probes

For a connected group acting irreducibly and nontrivially on `E`, the orbit of any nonzero linear
probe reads an interval of values on every nonzero vector (`sweeps_orbit`). The adjoint action of a
connected group on a simple real Lie algebra is an example (`sweeps_adjoint`).
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace Kpz.ModeExclusion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- The orbit of a nonzero probe under a connected irreducible group sweeps an interval. -/
theorem sweeps_orbit [PreconnectedSpace G] (ρ : G →* (E →L[ℝ] E))
    (hc : ∀ a, Continuous fun g => ρ g a)
    (hirr : ∀ W : Submodule ℝ E, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnt : ∃ g a, ρ g a ≠ a) {f : StrongDual ℝ E} (hf : f ≠ 0) :
    Sweeps fun g => f ∘L ρ g := by
  intro a ha
  have hcon : Continuous fun g => f (ρ g a) := f.continuous.comp (hc a)
  by_cases hne : ∃ g h, f (ρ g a) < f (ρ h a)
  · obtain ⟨g, h, hgh⟩ := hne
    refine ⟨_, _, hgh, fun x hx => ?_⟩
    exact (isPreconnected_range hcon).ordConnected.out ⟨g, rfl⟩ ⟨h, rfl⟩ (Ioo_subset_Icc_self hx)
  exfalso
  have hconst : ∀ g h, f (ρ g a) = f (ρ h a) := fun g h =>
    le_antisymm (not_lt.1 fun q => hne ⟨h, g, q⟩) (not_lt.1 fun q => hne ⟨g, h, q⟩)
  let W : Submodule ℝ E :=
    { carrier := {w | ∀ g h, f (ρ g w) = f (ρ h w)}
      zero_mem' := fun g h => by simp
      add_mem' := fun {v w} hv hw g h => by simp only [map_add, hv g h, hw g h]
      smul_mem' := fun c w hw g h => by simp only [map_smul, hw g h] }
  have hW : W = ⊤ := by
    refine (hirr W fun k w hw g h => ?_).resolve_left fun h0 => ?_
    · have := hw (g * k) (h * k)
      simpa only [map_mul, mul_apply_eq_comp] using this
    · have : a ∈ W := hconst
      rw [h0, Submodule.mem_bot] at this
      exact ha this
  have hinv : ∀ g w, f (ρ g w) = f w := fun g w => by
    have : w ∈ W := by rw [hW]; exact Submodule.mem_top
    simpa using this g 1
  rcases hirr (LinearMap.ker (f : E →ₗ[ℝ] ℝ)) (fun g w hw => by
    rw [LinearMap.mem_ker] at hw ⊢
    exact (hinv g w).trans hw) with h | h
  · obtain ⟨g, b, hb⟩ := hnt
    refine hb (sub_eq_zero.1 ?_)
    have : ρ g b - b ∈ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.2 (hinv g b)
    rwa [h, Submodule.mem_bot] at this
  · refine hf (ContinuousLinearMap.ext fun w => ?_)
    have : w ∈ LinearMap.ker (f : E →ₗ[ℝ] ℝ) := by rw [h]; exact Submodule.mem_top
    exact this

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- The infinitesimal action `y ↦ [x, y]` of a Lie algebra `L` on itself, in a normed copy `E` of
`L`. -/
def adjointMap [FiniteDimensional ℝ E] (e : L ≃ₗ[ℝ] E) (x : L) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ LieAlgebra.ad ℝ L x ∘ₗ e.symm.toLinearMap)

@[simp] lemma adjointMap_apply [FiniteDimensional ℝ E] (e : L ≃ₗ[ℝ] E) (x : L) (w : E) :
    adjointMap e x w = e ⁅x, e.symm w⁆ := rfl

/-- A connected group which acts on a simple real Lie algebra and contains the inner automorphisms
`exp (t ad x)` has probes that sweep intervals. -/
theorem sweeps_adjoint [FiniteDimensional ℝ E] [LieAlgebra.IsSimple ℝ L] (e : L ≃ₗ[ℝ] E)
    [PreconnectedSpace G] (ρ : G →* (E →L[ℝ] E)) (hc : ∀ a, Continuous fun g => ρ g a)
    (hexp : ∀ (x : L) (t : ℝ), ∃ g, ρ g = NormedSpace.exp (t • adjointMap e x))
    {f : StrongDual ℝ E} (hf : f ≠ 0) : Sweeps fun g => f ∘L ρ g := by
  have hder : ∀ (x : L) (w : E), HasDerivAt (fun t : ℝ => NormedSpace.exp (t • adjointMap e x) w)
      (e ⁅x, e.symm w⁆) 0 := by
    intro x w
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (adjointMap e x) (0 : ℝ)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)
    refine h.congr_deriv ?_
    simp
  refine sweeps_orbit ρ hc (fun W hW => ?_) ?_ hf
  · -- an invariant subspace is an ideal
    have hbr : ∀ (x : L) (w : E), w ∈ W → e ⁅x, e.symm w⁆ ∈ W := by
      intro x w hw
      have hcl : IsClosed (W : Set E) := W.isClosed_of_finiteDimensional
      refine hcl.mem_of_tendsto (hder x w).tendsto_slope_zero (Eventually.of_forall fun t => ?_)
      have h2 : ∀ t : ℝ, NormedSpace.exp (t • adjointMap e x) w ∈ W := fun t => by
        obtain ⟨g, hg⟩ := hexp x t
        rw [← hg]; exact hW g w hw
      exact W.smul_mem _ (W.sub_mem (h2 _) (h2 _))
    let I : LieIdeal ℝ L :=
      { W.comap e.toLinearMap with
        lie_mem := @fun (x : L) (w : L) hw => by
          have := hbr x (e w) hw
          rwa [e.symm_apply_apply] at this }
    have hI : ∀ w : E, w ∈ W ↔ e.symm w ∈ I := fun w => by
      change _ ↔ e (e.symm w) ∈ W
      rw [e.apply_symm_apply]
    rcases LieAlgebra.IsSimple.eq_bot_or_eq_top I with h | h
    · left
      ext w
      rw [hI, h, LieSubmodule.mem_bot, Submodule.mem_bot, e.symm.map_eq_zero_iff]
    · right
      ext w
      rw [hI, h]
      exact ⟨fun _ => Submodule.mem_top, fun _ => LieSubmodule.mem_top _⟩
  · by_contra hcon
    push Not at hcon
    refine LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L) ⟨fun x w => ?_⟩
    have h1 : (fun t : ℝ => NormedSpace.exp (t • adjointMap e x) (e w)) = fun _ => e w := by
      funext t
      obtain ⟨g, hg⟩ := hexp x t
      rw [← hg]; exact hcon g _
    have h2 := hder x (e w)
    rw [h1, e.symm_apply_apply] at h2
    exact e.map_eq_zero_iff.1 (h2.unique (hasDerivAt_const _ _))

end Kpz.ModeExclusion
