import Kpz.YangianRange.CrossingRotation

/-!
# A regular choice of the insertion

Use the projection at infinity to solve for an insertion at nearby
rapidities. The coefficient operator is the identity at the origin,
so it has an analytic inverse. This choice respects the symmetry and
makes the remaining error perpendicular to the differences of translates.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

section Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma regular_linear [FiniteDimensional ℂ E] (L : E →ₗ[ℂ] F) {f : ℂ → E}
    (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun z => L (f z)) 0 :=
  (L.toContinuousLinearMap.analyticAt _).comp hf

lemma regular_apply {A : ℂ → E →L[ℂ] F} {f : ℂ → E}
    (ha : AnalyticAt ℂ A 0) (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun z => A z (f z)) 0 :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] F)).analyticAt_bilinear _).comp (ha.prod hf)


lemma regular_solve [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (D : F →ₗ[ℂ] Module.End ℂ E) {R : ℂ → F} (hr : AnalyticAt ℂ R 0)
    {f : ℂ → E} (hf : AnalyticAt ℂ f 0) :
    ∃ X : ℂ → E, AnalyticAt ℂ X 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ),
      (X z + D (R z) (X z) - D (R 0) (X z) = f z) ∧
      (∀ Y, Y + D (R z) Y - D (R 0) Y = 0 → Y = 0) := by
  let L : F →ₗ[ℂ] E →L[ℂ] E := LinearMap.toContinuousLinearMap.toLinearMap.comp D
  let T : ℂ → E →L[ℂ] E := fun z => 1 + L (R z) - L (R 0)
  have ht : AnalyticAt ℂ T 0 :=
    (analyticAt_const.fun_add (regular_linear L hr)).fun_sub analyticAt_const
  have h₀ : T 0 = 1 := add_sub_cancel_right ..
  let X : ℂ → E := fun z => Ring.inverse (T z) (f z)
  refine ⟨X,regular_apply (inverse_regular ht h₀) hf,?_⟩
  filter_upwards [inverse_near ht.continuousAt h₀] with z hz
  change (T z (X z) = f z) ∧ (∀ Y, T z Y = 0 → Y = 0)
  constructor
  · rw [show X z = Ring.inverse (T z) (f z) from rfl,← mul_apply_eq_comp,
      hz.1,one_apply_eq_self]
  intro Y hY
  have he := congrArg (fun x => Ring.inverse (T z) x) hY
  rwa [← mul_apply_eq_comp,hz.2,one_apply_eq_self,map_zero] at he

end Analysis

abbrev End (d m : ℕ) := Module.End ℂ (register d m)

def perturbation (d m : ℕ) [NeZero d] : Two d →ₗ[ℂ] End d m where
  toFun R := (lift d m).comp (cut R)
  map_add' R S := by
    apply LinearMap.ext
    intro X
    change lift d m (cut (R+S) X) = lift d m (cut R X) + lift d m (cut S X)
    rw [cut_apply,cut_apply,cut_apply,map_add,map_add,Matrix.mul_add,Matrix.add_mul,
      add_sub_add_comm,map_add]
  map_smul' c R := by
    apply LinearMap.ext
    intro X
    change lift d m (cut (c • R) X) = c • lift d m (cut R X)
    rw [cut_apply,cut_apply,map_smul,map_smul,smul_mul_assoc,mul_smul_comm,
      ← smul_sub,map_smul]

def operator (m : ℕ) (R : Two d) : End d m := 1 + perturbation d m R - perturbation d m 1

lemma operator_apply (R : Two d) (X : register d m) :
    operator m R X = X + lift d m (cut R X) - lift d m (cut 1 X) := rfl

lemma operator_mean (R : Two d) (X : register d m) : trR (operator m R X) = trR X := by
  rw [operator_apply,trR_sub,trR_add,(lift_fits _).1,(lift_fits _).1,add_zero,sub_zero]

lemma operator_one (d m : ℕ) [NeZero d] : operator m (1:Two d) = 1 :=
  add_sub_cancel_right ..

lemma operator_joint {R : Two d} (hr : Conserves V R) (a : Fin N) (X : register d m) :
    adM (jointCharge (V.T a)) (operator m R X) =
      operator m R (adM (jointCharge (V.T a)) X) := by
  have ho : Conserves V 1 := fun _ => Commute.one_left _
  rw [operator_apply,map_sub,map_add,← joint_lift,← joint_lift,joint_cut hr,joint_cut ho,
    operator_apply]

namespace Germ

variable {Q : RationalSquare V} (g : Germ Q)

theorem solve {F : ℂ → register d (m+1)} (hf : AnalyticAt ℂ F 0)
    (hs : ∀ᶠ z in 𝓝[≠] (0:ℂ), Symmetric V (F z)) :
    ∃ X : ℂ → register d m, AnalyticAt ℂ X 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), Symmetric V (X z) ∧
      trR (X z) = 0 ∧ lift d m (F z - cut (g.R z) (X z)) = 0 := by
  obtain ⟨X,ha,hx⟩ := regular_solve (perturbation d m) g.regular
    (regular_linear (lift d m) hf)
  refine ⟨X,ha,?_⟩
  filter_upwards [hs,g.data,eventually_nhdsWithin_of_eventually_nhds hx] with z hz hd h
  rw [g.origin] at h
  have he : operator m (g.R z) (X z) = lift d m (F z) := h.1
  have hn : trR (X z) = 0 := by
    rw [← operator_mean (g.R z),he,(lift_fits _).1]
  refine ⟨fun a => ?_,hn,?_⟩
  · apply sub_eq_zero.mp
    rw [← ad_apply]
    apply h.2
    have hj := congrArg (adM (jointCharge (V.T a))) he
    rw [operator_joint hd.1,← joint_lift,ad_eq_zero (hz a).eq,map_zero] at hj
    exact hj
  rw [operator_apply,lift_cut,hn,map_zero,sub_zero,add_sub_cancel_left] at he
  rw [map_sub,he,sub_self]

end Germ
end Kpz.Yangian.Range.Crossing
