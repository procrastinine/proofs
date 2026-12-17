import Kpz.ThermalTransport.EndLimit

/-!
# Thermal covariances with a remote register

A bounded perturbation at either end of the open chain leaves the
thermodynamic limit of local covariances unchanged. This applies even
when the register remains attached to the system while taking the
limit.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace

namespace Kpz.ThermalTransport

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
variable {d : ℕ} [NeZero d] {η : Bond d} {B β : ℝ}

open Auxiliary

/-- Local physical observable in an open chain with an auxiliary register. -/
def siteBox (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) (v : Loc d) :=
  siteHom α _ (inBox n 0 v)

namespace GibbsLimit

variable (G : GibbsLimit η β) (b : Bool) {X : ∀ n : ℕ, Joint α d (edges n+1)}
    (hX : ∀ n, Perturbation (endSite b (edges n)) (X n) B)

include hX in
theorem perturbed_covariance (v w : Loc d) :
    Tendsto (fun n => covariance (free η α (edges n) + X n) (siteBox α n v) (siteBox α n w) β)
      atTop (𝓝 (G.Q v w)) := by
  obtain ⟨r,hr⟩ := v.2
  obtain ⟨s,hs⟩ := w.2
  have hv : Supported v (r+s) := HL_mono (Iv_subset (by omega) (by push_cast; omega)) hr
  have hw : Supported w (r+s) := HL_mono (Iv_subset (by omega) (by push_cast; omega)) hs
  let A (n : ℕ) := (inBox n 0 v)ᴴ
  let D (n : ℕ) := inBox n 0 w
  let V := (d:ℝ)^(2*(r+s)+1) * ‖v‖
  let W := (d:ℝ)^(2*(r+s)+1) * ‖w‖
  have hA : ∀ᶠ n in atTop, ‖A n‖ ≤ V := by
    filter_upwards [eventually_ge_atTop (r+s)] with n hn
    simpa [A,V,Matrix.l2_opNorm_conjTranspose] using hv.op_norm n 0 (by omega)
  have hD : ∀ᶠ n in atTop, ‖D n‖ ≤ W := by
    filter_upwards [eventually_ge_atTop (r+s)] with n hn
    simpa [D,W] using hw.op_norm n 0 (by omega)
  let J (n : ℕ) := free η α (edges n) + X n
  have h₁ := end_limit η β b hX (A := A)
    (fun n => (fixed_central hv n).adjoint) hA
  have h₂ := end_limit η β b hX (A := D) (fixed_central hw) hD
  have h₃ := end_limit η β b hX (A := fun n => A n * D n) (D := V*W)
    (fun n => (fixed_central hv n).adjoint.mul (fixed_central hw n)) (by
      filter_upwards [hA,hD] with n hn hn'
      exact (norm_mul_le _ _).trans (mul_le_mul hn hn' (norm_nonneg _) ((norm_nonneg _).trans hn)))
  have hb : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n => gibbs (J n) β (siteHom α _ (D n))) := by
    refine ⟨W,?_⟩
    rw [eventually_map]
    filter_upwards [hD] with n hn
    exact (norm_gibbs_le _ _ _ ((hX n).hermitian η)).trans ((norm_siteHom _ _).trans hn)
  have hc : IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun n => gibbs (chainH η n) β (A n)) := by
    refine ⟨V,?_⟩
    rw [eventually_map]
    filter_upwards [hA] with n hn
    exact (norm_gibbs_le _ _ _ (chain_Hermitian η n)).trans hn
  have h := (G.converges v w 0).add
    ((h₃.sub (h₁.zero_mul_isBoundedUnder_le hb)).sub (isBoundedUnder_le_mul_tendsto_zero hc h₂))
  rw [sub_zero,sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [siteBox,covariance,connected,J,A,D,conjTranspose_siteHom,map_mul]
  ring

include hX in
theorem perturbed_variance (v : Loc d) :
    Tendsto (fun n => (covariance (free η α (edges n) + X n) (siteBox α n v) (siteBox α n v) β).re)
      atTop (𝓝 (‖G.form.embed v‖^2)) := by
  have h := (Complex.continuous_re.tendsto _).comp (G.perturbed_covariance b hX v v)
  rw [← G.inner_embed,inner_self_eq_norm_sq_to_K] at h
  simpa only [Function.comp_def,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    Complex.ofReal_re] using h

end GibbsLimit
end Kpz.ThermalTransport
