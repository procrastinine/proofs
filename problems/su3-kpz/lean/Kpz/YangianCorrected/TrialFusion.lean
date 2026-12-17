import Kpz.YangianCorrected.ShorterQuotient
import Kpz.YangianCorrected.RegisterGrowth

/-!
# Holomorphic variation of the compressed doublets

Compression and insertion of a doublet are fixed linear maps. The
coefficient recurrence therefore supplies variation in each correction
parameter, even for the full matrix of a symmetric register.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

lemma flatten_diff {F : ℂ → Block (Mat α)} (h : Holomorphic F) :
    Differentiable ℂ (fun z => flatten (F z)) := by
  let L : (Fin 2 → Fin 2 → Mat α) →ₗ[ℂ] PairM α (Fin 2) :=
    { toFun := fun M => flatten (Matrix.of M)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Differentiable ℂ (fun z i j => F z i j) :=
    differentiable_pi.mpr fun i => differentiable_pi.mpr (h i)
  exact L.toContinuousLinearMap.differentiable.comp hF

lemma coefficients_diff {F : ℂ → ℕ → Block (Mat α)}
    (h : ∀ n, Holomorphic (fun z => F z n)) (i : Fin s) (n : ℕ) :
    Differentiable ℂ (fun z => coefficients (F z) s i n) := by
  have he := flatten_diff ((h n).smul (((2:ℂ)⁻¹)^n))
  exact (thA i).toLinearMap.toContinuousLinearMap.differentiable.comp he

lemma trial_diff {F : ℂ → ℕ → Block (Mat α)}
    (h : ∀ n, Holomorphic (fun z => F z n)) (p s : ℕ) (z : ℂ) :
    Differentiable ℂ (fun w => trial (F w) p s z) := by
  refine (contraction α s).differentiable.comp (f:=fun w =>
    Doublet.fuse (coefficients (F w) s) label (Doublet.order p s) z) ?_
  unfold Doublet.fuse
  generalize List.finRange s = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons]
    refine Differentiable.mul ?_ ih
    unfold Doublet.trunc
    exact Differentiable.fun_sum fun n _ => (coefficients_diff h i n).const_smul
      (Doublet.shifted s (label i) z ^ n)

variable [Nonempty α] {p : ℕ} {D b : ℝ}

open Metric

def build {ι : Type*} [DecidableEq ι] (F : (ι → ℂ) → ℕ → Block (Mat α))
    (hs : 0 < s) (hb : b ≤ 1) (hd : Real.exp (4*D*b) ≤ 3/2)
    (hf : ∀ v i n, Holomorphic (fun w => F (Function.update v i w) n))
    (ht : ∀ v, (∀ i, ‖v i‖ ≤ Real.sqrt s) →
      Doublet.Controlled (coefficients (F v) s) label (Doublet.order p s) D (Real.sqrt s)) :
    Trial (PairM (SymIdx 2 s) α) ι p s b where
  value v := trial (F v) p s
  expansion v := formal (F v) s
  close v hv z hz := by
    have hu := ht v hv
    refine (trial_uniform hu (hz.le.trans hb)).trans ?_
    have he := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hz.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
        (zero_le_one.trans hu.constant)))
    linarith only [he,hd]
  vertical v _ :=
    (contraction α s).differentiable.comp_differentiableOn
      ((Doublet.differentiable_fuse (coefficients (F v) s) (Doublet.order p s) hs
        bounded_labels).mono (ball_subset_ball hb))
  horizontal v _ z _ i := (trial_diff (hf v i) p s z).differentiableOn
  jet v := Jet.fusion hs (contraction α s) (coefficients (F v) s) label (le_refl _)

end Kpz.Yangian.Corrected.Symmetric
