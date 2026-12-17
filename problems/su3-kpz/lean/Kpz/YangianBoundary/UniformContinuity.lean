import Kpz.YangianBoundary.UniformProjection

/-!
# Varying a flow and its thermodynamic state together

On finite coefficient spaces the Hessian of the first spin moment
is a continuous bilinear form depending continuously on its base
point. We evaluate it with state βc and direction Sc, both of which
vary with the chosen flow. The exchange identity gives continuity
of the susceptibility on the same domain.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

open scoped ContDiff

namespace Kpz.ThermalHierarchy.Regular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Flows → ℝ} (R : Regular M) (L : E →ₗ[ℝ] Flows)

include R

lemma pullback_hess (z a b : E) :
    hess M (L z) (L a) (L b) =
      fderiv ℝ (fderiv ℝ (fun v => M (L v))) z a b := by
  let f (v : E) := M (L v)
  have hf : ContDiff ℝ ∞ f := by simpa only [zero_add] using R L 0
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add z)
  have he : (fun t : ℝ => direction M (L z + t • L a) (L b)) =
      (fun y => fderiv ℝ f y b) ∘ (fun t : ℝ => z + t • a) := by
    funext t
    simpa only [f,Function.comp_apply,zero_add,map_add,map_smul] using R.pullback L 0 (z+t • a) b
  have hd := (hs.differentiable (by simp) (z+(0:ℝ) • a)).hasFDerivAt.clm_apply (hasFDerivAt_const b _)
  rw [hess,he]
  simpa [f] using
    (hd.comp_hasDerivAt (0:ℝ) h).deriv

theorem hess_continuous :
    Continuous (fun z : E × ℝ => hess M (z.2 • L z.1) (shift (L z.1)) (shift (L z.1))) := by
  let P := L.coprod (shift.comp L)
  let f (x : E × E) := M (P x)
  have hf : ContDiff ℝ ∞ f := by simpa only [zero_add] using R P 0
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hh : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hs.fderiv_right (by simp)
  have h₁ : Continuous (fun z : E × ℝ => (z.2 • z.1,(0:E))) :=
    (continuous_snd.smul continuous_fst).prodMk continuous_const
  have h₂ : Continuous (fun z : E × ℝ => ((0:E),z.1)) :=
    continuous_const.prodMk continuous_fst
  refine (((hh.continuous.comp h₁).clm_apply h₂).clm_apply h₂).congr ?_
  intro z
  simpa only [P,f,LinearMap.coprod_apply,LinearMap.comp_apply,Function.comp_apply,map_smul,
    map_zero,add_zero,zero_add] using (R.pullback_hess P (z.2 • z.1,0) (0,z.1) (0,z.1)).symm

theorem exchange_continuous :
    Continuous (fun z : E × ℝ => direction M (z.2 • L z.1) (axis 0)) := by
  let P := L.coprod ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (axis 0))
  let f (x : E × ℝ) := M (P x)
  have hf : ContDiff ℝ ∞ f := by simpa only [zero_add] using R P 0
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h₁ : Continuous (fun z : E × ℝ => (z.2 • z.1,(0:ℝ))) :=
    (continuous_snd.smul continuous_fst).prodMk continuous_const
  refine ((hs.continuous.comp h₁).clm_apply (continuous_const (y:=((0:E),(1:ℝ))))).congr ?_
  intro z
  simpa only [P,f,LinearMap.coprod_apply,LinearMap.smulRight_apply,LinearMap.id_apply,
    Function.comp_apply,map_smul,map_zero,zero_smul,one_smul,add_zero,zero_add] using
    (R.pullback P 0 (z.2 • z.1,0) (0,1)).symm

end Kpz.ThermalHierarchy.Regular

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] Flows)

theorem susceptibility_continuous (hv : V.act v ≠ 0) :
    Continuous (fun z : E × ℝ => Q.susceptibility v (z.2 • F z.1)) := by
  have R : Regular (Q.moment v) := Q.moment_regular v
  refine (continuous_const.mul (R.exchange_continuous F) (f:=fun _ => -(G.Cadj/2))).congr ?_
  intro z
  rw [Pi.mul_apply,(Q.statics v hv).exchange]
  have := G.Cadj_pos
  field_simp

def currentLinear (m : ℕ) [NeZero m] : Flows →ₗ[ℝ] Two (d^m) where
  toFun c := twoMap d m (∑ a, anchored m (Q.flowDensity (index m 2 (0,a)) c)
    (index m 2 (0,a)) (V.act v))
  map_add' c u := by
    simp only [map_add,anchored,ad_apply,Matrix.add_mul,Matrix.mul_add,
      add_sub_add_comm,smul_add,Finset.sum_add_distrib]
  map_smul' t c := by
    simp only [map_smul,anchored,ad_apply,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,
      RingHom.id_apply]
    rw [← Complex.coe_smul]
    simp only [← Complex.coe_smul t,smul_comm (-Complex.I) (t:ℂ),← Finset.smul_sum,map_smul]

lemma currentTerm_bond : (Q.currentTerm hc v).bond = Q.currentLinear v m c := rfl

end Kpz.Yangian.RationalSquare
