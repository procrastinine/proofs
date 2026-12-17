import Kpz.ModeExclusion.BrownianGrid
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# Two-sided Brownian spatial increments

We allow an arbitrary random height at the origin. All assertions
concern differences. On every half-line we subtract the initial
value before applying the Gaussian-process theorem.
-/
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω → ℝ → ℝ} {x y δ η : ℝ}


/-- Brownian increments of variance two per unit distance. -/
structure SpatialBrownian (μ : Measure Ω) (B : Ω → ℝ → ℝ) : Prop where
  paths : ∀ᵐ ω ∂μ, Continuous (B ω)
  independent : HasIndepIncrements (fun x ω => B ω x) μ
  law : ∀ x y : ℝ, x ≤ y →
    HasLaw (fun ω => B ω y - B ω x) (gaussianReal 0 (2*(y-x)).toNNReal) μ

namespace SpatialBrownian

variable (h : SpatialBrownian μ B)
include h

section
omit [IsProbabilityMeasure μ]

lemma standardized (x : ℝ) (hδ : 0 < δ) :
    HasLaw (increment B x δ) (gaussianReal 0 1) μ := by
  have g := gaussianReal_const_mul (h.law x (x+δ) (by linarith)) (Real.sqrt (2*δ))⁻¹
  have he : NNReal.mk (((Real.sqrt (2*δ))⁻¹)^2) (sq_nonneg _) *
      (2*(x+δ-x)).toNNReal = 1 := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_one,Real.coe_toNNReal _ (by linarith),
      inv_pow,Real.sq_sqrt (by positivity),add_sub_cancel_left,inv_mul_cancel₀ (by positivity)]
  rwa [mul_zero,he] at g

lemma ordered (hδ : 0 < δ) (hη : 0 < η) (hs : x+δ ≤ y) :
    IndepFun (increment B x δ) (increment B y η) μ := by
  let t : Fin 4 → ℝ := ![x,x+δ,y,y+η]
  have hm : Monotone t := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i <;> simp [t] <;> linarith
  have h₀ := (h.independent 3 t hm).indepFun (by decide : (0:Fin 3) ≠ 2)
  exact h₀.comp (φ := fun z => (Real.sqrt (2*δ))⁻¹ * z)
    (ψ := fun z => (Real.sqrt (2*η))⁻¹ * z) (by fun_prop) (by fun_prop)

lemma mesh_law (p : ℕ) (x : ℝ) (hδ : 0 < δ) : Standard μ (mesh B p x δ) := by
  refine ⟨fun i => h.standardized _ hδ,?_⟩
  let t := fun i : Fin (p+1) => x + (i:ℝ)*δ
  have hm : Monotone t := by
    intro i j hij
    have he : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right he hδ.le) _
  have g := (h.independent p t hm).comp (fun _ z => (Real.sqrt (2*δ))⁻¹ * z) (by intro; fun_prop)
  unfold mesh increment
  simpa only [t,increment,Function.comp_def,Fin.val_succ,Fin.val_castSucc,
    Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using g

lemma gaussian_from (z : ℝ) :
    IsGaussianProcess (fun x : Set.Ici z => fun ω => B ω x - B ω z) μ := by
  apply HasIndepIncrements.isGaussianProcess
  · exact fun t => (h.law z t t.property).hasGaussianLaw
  · exact Eventually.of_forall fun _ => sub_self _
  intro p t ht
  have g := h.independent p (fun i => (t i : ℝ)) (fun _ _ hij => ht hij)
  simpa only [sub_sub_sub_cancel_right] using g

end

lemma normal (x y : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    JointNormal μ (increment B x δ) (increment B y η) := by
  let z := min x y
  have hx : z ≤ x := min_le_left _ _
  have hy : z ≤ y := min_le_right _ _
  let t : Fin 4 → Set.Ici z :=
    ![⟨x,hx⟩,⟨x+δ,by change z ≤ _; linarith⟩,⟨y,hy⟩,⟨y+η,by change z ≤ _; linarith⟩]
  have g := (h.gaussian_from z).hasGaussianLaw_increments (n:=3) (t:=t)
  intro a b
  let A := a • increment B x δ + b • increment B y η
  have ha : HasGaussianLaw A μ := by
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
      a • ((Real.sqrt (2*δ))⁻¹ • ContinuousLinearMap.proj 0) +
      b • ((Real.sqrt (2*η))⁻¹ • ContinuousLinearMap.proj 2)
    apply (g.map L).congr
    filter_upwards with ω
    change a*((Real.sqrt (2*δ))⁻¹*((B ω (x+δ)-B ω z)-(B ω x-B ω z))) +
      b*((Real.sqrt (2*η))⁻¹*((B ω (y+η)-B ω z)-(B ω y-B ω z))) = _
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    rfl
  have hc : Centered μ A := ((Normal.centered (h.standardized x hδ)).scale a).add
    ((Normal.centered (h.standardized y hη)).scale b)
  have he := ha.map_eq_gaussianReal
  rw [hc.mean] at he
  exact ⟨_,ha.aemeasurable,he⟩

theorem grid : BrownianGrid μ B :=
  ⟨fun p x _ => h.mesh_law p x,fun x y _ _ => h.normal x y⟩

end SpatialBrownian

end Kpz.ModeExclusion
