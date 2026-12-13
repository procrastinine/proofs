import Kpz.Profile.WaveExchangeRelation
import Kpz.Profile.ScatterCreation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Uniqueness at large positive integral shifts
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


namespace RectangleModule

variable (R : RectangleModule κ d a s)

local instance : Fintype (Transfer d a) :=
  Fintype.ofInjective (fun p => (p.src,p.dst)) (by
    rintro ⟨i,j,_,_⟩ ⟨k,l,_,_⟩ h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl)

private abbrev Targets (κ : Type) (d a : ℕ) :=
  (κ → ℂ) × (Transfer d a → Matrix κ κ ℂ)

private def leading : Matrix κ κ ℂ →L[ℂ] Targets κ d a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => (D *ᵥ R.ξ, fun p => D * R.step p)
      map_add' := by
        intro D E
        simp only [add_mulVec,Matrix.add_mul]
        rfl
      map_smul' := by
        intro z D
        simp only [smul_mulVec,Matrix.smul_mul,RingHom.id_apply]
        rfl }

private def correction : Matrix κ κ ℂ →L[ℂ] Targets κ d a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun D => (0, fun p => R.residue p D)
      map_add' := by
        intro D E
        refine Prod.ext (by simp) (funext fun p => ?_)
        change R.residue p (D + E) = R.residue p D + R.residue p E
        simp only [residue, Matrix.add_mul,Matrix.mul_add,add_sub_add_comm,
          smul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro z D
        refine Prod.ext (by simp) (funext fun p => ?_)
        change R.residue p (z • D) = z • R.residue p D
        simp only [residue,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,← Finset.smul_sum]
        rw [smul_comm (s:ℂ) z, ← smul_sub] }

private lemma leading_injective : Function.Injective R.leading := by
  intro D E h
  have h₁ : D *ᵥ R.ξ = E *ᵥ R.ξ := congrArg Prod.fst h
  have h₂ (p) : D * R.step p = E * R.step p := congrFun (congrArg Prod.snd h) p
  have ha (v : κ → ℂ) : D *ᵥ v = E *ᵥ v := by
    have hv : R.creations ≤ LinearMap.ker (D.mulVecLin - E.mulVecLin) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨L,rfl⟩
      change D *ᵥ R.create L - E *ᵥ R.create L = 0
      apply sub_eq_zero.mpr
      cases L with
      | nil => rw [create_nil,h₁]
      | cons p L => rw [create_cons,mulVec_mulVec,h₂,mulVec_mulVec]
    exact sub_eq_zero.mp (hv (R.mem_creations v))
  exact Matrix.ext_of_mulVec_single fun _ => ha _

theorem top_unique :
    ∀ᶠ n : ℕ in atTop, ∀ D E, R.TopEquation (n:ℂ) D → R.TopEquation (n:ℂ) E → D = E := by
  let f (n : ℕ) := R.leading - ((n:ℂ)⁻¹) • R.correction
  have ht : Tendsto f atTop (𝓝 R.leading) := by
    have h₀ : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hl := (tendsto_const_nhds (x := R.leading)).sub
      (h₀.smul (tendsto_const_nhds (x := R.correction)))
    have hz : (0:ℂ) • R.correction = 0 := by
      apply ContinuousLinearMap.ext
      intro D
      change (0:ℂ) • R.correction D = 0
      exact zero_smul _ _
    rw [hz,sub_zero] at hl
    exact hl
  filter_upwards [ht.eventually (ContinuousLinearMap.isOpen_injective.eventually_mem
    R.leading_injective),eventually_gt_atTop 0] with n hn hn'
  have he (D) (h : R.TopEquation (n:ℂ) D) : f n D = (R.ξ,0) := by
    refine Prod.ext ?_ (funext fun p => ?_)
    · change D *ᵥ R.ξ - (n:ℂ)⁻¹ • (0 : κ → ℂ) = R.ξ
      rw [smul_zero,sub_zero,h.1]
    · change D * R.step p - (n:ℂ)⁻¹ • R.residue p D = 0
      rw [← h.2 p,inv_smul_smul₀ (by exact_mod_cast hn'.ne'), sub_self]
  exact fun D E h k => hn ((he D h).trans (he E k).symm)

end RectangleModule


end Kpz.Profile.Scatter
