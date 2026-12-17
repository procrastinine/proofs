import Kpz.ThermalPressure.JointCoefficient
import Kpz.Profile.WaveAbelMass

/-!
# Binomial translation moments of the projected equilibrium cuts
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

theorem spectral_pair (D : Transform ρ e) {x : H} (hx : x ∈ cyclicSpace ρ e)
    (f : C(X,ℂ)) :
    ∫ y, f y * ((‖coeff D x y‖^2 : ℝ) : ℂ) ∂cyclicLaw ρ e = ⟪x,ρ f x⟫_ℂ := by
  rw [← inner_coeff D _ (cyclicSpace_invariant _ _ _ _ hx),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeff_mul D x f] with y hy
  rw [RCLike.inner_apply,hy,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Forward translation averaged with the identity. -/
def meanShift (E : Equilibrium H) := (1/2 : ℂ) • (1 + spatial E 1)

theorem Model.moment (A : Model E R ρ) (D : Transform ρ e)
    {x : H} (hx : x ∈ cyclicSpace ρ e) (n : ℕ) :
    Abel.moments (cyclicLaw ρ e) (fun y => ‖coeff D x y‖^2)
      (Abel.mean (A.space 1)) n = ⟪x,(meanShift E ^ n) x⟫_ℂ := by
  let f : C(X,ℂ) := ((1/2 : ℂ) • (1 + A.space 1))^n
  have hρ : ρ f = meanShift E ^ n := by
    unfold f
    rw [map_pow,map_smul,map_add,map_one,A.shift]
    rfl
  have hf (y : X) : f y = (Abel.mean (A.space 1) y)^n := by
    simp only [f, ContinuousMap.pow_apply, ContinuousMap.smul_apply,
      ContinuousMap.add_apply,ContinuousMap.one_apply,smul_eq_mul, Abel.mean]
    ring
  rw [← hρ,← spectral_pair D hx f]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [hf])

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X] in
theorem Model.space_unit (A : Model E R ρ) (m : ℤ) (x : X) :
    ‖A.space m x‖ = 1 :=
  unitary_value ρ A.faithful (by rw [A.shift]; exact spatial_unitary E m) x

theorem Model.abel (A : Model E R ρ) (D : Transform ρ e)
    {x : H} (hx : x ∈ cyclicSpace ρ e) {a δ B : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : ∀ n : ℕ, ‖⟪x,(meanShift E ^ n) x⟫_ℂ‖ ≤ B/(1+a)^n)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) (hk : ‖1-ξ‖^2 ≤ a) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {s : Set X} (hs : MeasurableSet s) (hc : ∀ y ∈ s, ‖1-ξ*A.space 1 y‖ ≤ δ) :
    (∫ y in s, ‖coeff D x y‖^2 ∂cyclicLaw ρ e) ≤ 16*δ*B/a := by
  have hi : Integrable (fun y => ‖coeff D x y‖^2) (cyclicLaw ρ e) :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (coeff D x)).aestronglyMeasurable).mp (Lp.memLp _)
  exact Abel.mass_bound ha ha' hi (fun _ => sq_nonneg _)
    (A.space 1).continuous.measurable (fun _ => (A.space_unit _ _).le)
    (fun n => (A.moment D hx n).symm ▸ hb n) hξ hk hδ hδ' hs hc

end Joint

end Kpz.ThermalPressure
