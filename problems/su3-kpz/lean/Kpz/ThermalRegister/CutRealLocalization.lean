import Kpz.ThermalRegister.CutRealWindow
import Kpz.ThermalRegister.CutRealComparison

/-!
# Local approximants for thermal dynamics and integrated currents

A two-site observable determines a finite open-chain trajectory in
each centered interval. For times inside the propagation cone the same
geometric error applies at all inverse temperatures. Integrating the
finite matrices before passing to the thermal Hilbert space preserves
their support.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Kpz.Singlet

variable [NeZero d] (η : Bond d) (J : Obs d 2) (r : ℕ)

def realPrice := max (max 1 ‖J‖) (2 * (1 + 4 * ‖η.h‖) / Real.log (3/2))

lemma realPrice_ge : 1 ≤ realPrice η J := (le_max_left _ _).trans (le_max_left _ _)

lemma realMatrix_continuous : Continuous (realMatrix η J r) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_evo (η.HZ 0 (2*r+1)) (centralPair J r) t).continuousAt

end Auxiliary

namespace GibbsLimit

open Filter Kpz.Singlet

variable [NeZero d] {η : Bond d} {β : ℝ} (G : GibbsLimit η β) (J : Obs d 2)

lemma realBox_continuous (r : ℕ) : Continuous (fun t => G.form.embed (realBox η J r t)) :=
  (G.form.embed.comp (boxVector r)).toContinuousLinearMap.continuous.comp
    (realMatrix_continuous η J r)

lemma realBox_error (r : ℕ) (t : ℝ) (ht : realPrice η J * |t| ≤ r) :
    ‖G.form.U t (G.form.embed (pairVector J)) - G.form.embed (realBox η J (r+1) t)‖ ≤
      realPrice η J * (3/4:ℝ)^r := by
  have hc := realPrice_ge η J
  refine G.norm_le_of_real_error _ _ _ (by positivity) ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  exact (real_error η J (K:=1 + 4 * ‖η.h‖) (by positivity) (by linarith) hn
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans ht)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))

theorem real_localization :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℕ, ∃ v : ℝ → Loc d,
      (∀ t, Supported (v t) (r+1)) ∧ Continuous (fun t => G.form.embed (v t)) ∧
      ∀ t : ℝ, C*|t| ≤ r →
        ‖G.form.U t (G.form.embed (pairVector J)) - G.form.embed (v t)‖ ≤ C*(3/4:ℝ)^r :=
  ⟨realPrice η J,realPrice_ge η J,fun r =>
    ⟨realBox η J (r+1),fun _ => emb_mem _ _,G.realBox_continuous J _,G.realBox_error J r⟩⟩

theorem integral_localization :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (T : ℝ), C*|T| ≤ r →
      ∃ v : Loc d, Supported v (r+1) ∧
      ‖(∫ t in (0:ℝ)..T, G.form.U t (G.form.embed (pairVector J))) - G.form.embed v‖ ≤
        |T| * (C*(3/4:ℝ)^r) := by
  refine ⟨realPrice η J,realPrice_ge η J,?_⟩
  intro r T hT
  let v := boxVector (r+1) (∫ t in (0:ℝ)..T, realMatrix η J (r+1) t)
  have he : G.form.embed v = ∫ t in (0:ℝ)..T, G.form.embed (realBox η J (r+1) t) :=
    ((G.form.embed.comp (boxVector (r+1))).toContinuousLinearMap.intervalIntegral_comp_comm
      ((realMatrix_continuous η J (r+1)).intervalIntegrable _ _)).symm
  refine ⟨v,emb_mem _ _,?_⟩
  rw [he,← intervalIntegral.integral_sub ((G.form.group.cont _).intervalIntegrable _ _)
    ((G.realBox_continuous J (r+1)).intervalIntegrable _ _)]
  have h (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) T) :
      ‖G.form.U t (G.form.embed (pairVector J)) - G.form.embed (realBox η J (r+1) t)‖ ≤
        realPrice η J * (3/4:ℝ)^r := by
    have h₀ : |t| ≤ |T| := by
      simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc ht)
    exact G.realBox_error J r t ((mul_le_mul_of_nonneg_left h₀
      (zero_le_one.trans (realPrice_ge η J))).trans hT)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq (by rw [sub_zero,mul_comm])

end GibbsLimit
end Kpz.ThermalTransport
