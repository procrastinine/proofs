module

public import Quench.Rapidities.Removable

/-!
# Joint analyticity of the normalized counting equations
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {p : E}

@[fun_prop] theorem scaledSin_analytic (hg : AnalyticAt ℝ g p) (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun t => scaledSin (g t) (f t)) p :=
  hf.mul ((analyticAt_sin.dslope 0).comp (hg.mul hf))

@[fun_prop] theorem scaledSinh_analytic (hg : AnalyticAt ℝ g p) (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (fun t => scaledSinh (g t) (f t)) p :=
  hf.mul ((analyticAt_sinh.dslope 0).comp (hg.mul hf))

theorem phaseAngle_analytic (hg : AnalyticAt ℝ g p) (hf : AnalyticAt ℝ f p)
    (hg₀ : 0 ≤ g p) (ha : 0 < a) (hb : 2*g p*a ≤ π) :
    AnalyticAt ℝ (fun t => phaseAngle (g t) a (f t)) p := by
  simp_rw [phaseAngle_eq]
  have h₁ : AnalyticAt ℝ (fun t => scaledSinh (g t) (f t) * cos (g t*a)) p :=
    (scaledSinh_analytic hg hf).mul (analyticAt_cos.comp (hg.mul analyticAt_const))
  have h₂ : AnalyticAt ℝ (fun t => cosh (g t*f t) * scaledSin (g t) a) p :=
    (analyticAt_cosh.comp (hg.mul hf)).mul (scaledSin_analytic hg analyticAt_const)
  exact ((arctan_analytic _).comp (h₁.div h₂ (mul_pos (cosh_pos _)
    (scaledSin_pos hg₀ ha hb)).ne')).div_const

theorem phaseDensity_analytic (hg : AnalyticAt ℝ g p) (hf : AnalyticAt ℝ f p)
    (hg₀ : 0 ≤ g p) (ha : 0 < a) (hb : 2*g p*a ≤ π) :
    AnalyticAt ℝ (fun t => phaseDensity (g t) a (f t)) p := by
  simp_rw [phaseDensity_eq]
  apply AnalyticAt.div (scaledSin_analytic hg analyticAt_const)
    (analyticAt_const.mul (((scaledSinh_analytic hg hf).pow 2).add
      ((scaledSin_analytic hg analyticAt_const).pow 2)))
  have hs := scaledSin_pos hg₀ ha hb
  change 2*π * (scaledSinh (g p) (f p)^2 + scaledSin (g p) a^2) ≠ 0
  positivity

theorem ray_analytic {U : E → Fin n → ℝ}
    (hg : AnalyticAt ℝ g p) (hu : ∀ j, AnalyticAt ℝ (fun t => U t j) p)
    (hf : AnalyticAt ℝ f p) (hr : g p ∈ Set.Icc 0 (π/2)) :
    AnalyticAt ℝ (fun t => ray (g t) (U t) (f t)) p := by
  have h₀ := phaseAngle_analytic hg hf hr.1 (show (0:ℝ) < 1/2 by norm_num)
    (by linarith [hr.2,pi_pos])
  have h₁ (j : Fin n) : AnalyticAt ℝ (fun t => phaseAngle (g t) 1 (f t - U t j)) p :=
    phaseAngle_analytic hg (hf.sub (hu j)) hr.1 one_pos (by linarith [hr.2])
  exact (analyticAt_const.mul h₀).sub (Finset.univ.analyticAt_fun_sum (fun j _ => h₁ j))

end

theorem equations_analytic {p : ℝ × ℝ} (hp : p.1 ∈ Set.Icc 0 (π/2)) (u : Fin n → ℝ) :
    AnalyticAt ℝ (equations n) (p,u) := by
  have h₀ : AnalyticAt ℝ (fun w : (ℝ × ℝ) × (Fin n → ℝ) => w.1.1) (p,u) :=
    analyticAt_fst.comp analyticAt_fst
  have h₁ : AnalyticAt ℝ (fun w : (ℝ × ℝ) × (Fin n → ℝ) => w.1.2) (p,u) :=
    analyticAt_snd.comp analyticAt_fst
  have h₂ (j : Fin n) : AnalyticAt ℝ (fun w : (ℝ × ℝ) × (Fin n → ℝ) => w.2 j) (p,u) :=
    (analyticAt_pi_iff (f := fun j (w : (ℝ × ℝ) × (Fin n → ℝ)) => w.2 j)
      (e := (p,u)) (𝕜 := ℝ)).mp analyticAt_snd j
  exact analyticAt_pi_iff.mpr fun j =>
    ((ray_analytic (U := Prod.snd) h₀ h₂ (h₂ j) hp).sub analyticAt_const).sub h₁

end Quench.Bethe
end
