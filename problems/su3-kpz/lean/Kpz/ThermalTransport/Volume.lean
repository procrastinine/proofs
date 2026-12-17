import Kpz.ThermalTransport.MomentumFlow
import Kpz.ThermalState.GibbsNorm

/-!
# Infinite-volume thermal dynamics

The real-time covariance in the completed Gibbs space is the limit of
the ordinary Heisenberg correlations of finite open chains. The proof
uses static convergence at each fixed commutator order. No estimate on
the norm of the full finite Hamiltonian is required.
-/

noncomputable section

open Kpz.Setting Kpz.ThermalState Kpz.Singlet Matrix Filter
open scoped Topology InnerProductSpace Matrix.Norms.Frobenius

namespace Kpz.ThermalTransport

section Finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H A B : Matrix ι ι ℂ) (β : ℝ)

theorem gibbs_evo (t : ℝ) : gibbs H β (evo H t A) = gibbs H β A := by
  rw [evo,Matrix.mul_assoc,gibbs_cycle _ _ _ _ (commute_expI (Commute.refl H) t).symm,
    Matrix.mul_assoc,expI_neg_mul,Matrix.mul_one]

theorem covariance_evo (hH : Hᴴ = H) (t : ℝ) :
    covariance H (evo H t A) (evo H t B) β = covariance H A B β := by
  rw [covariance,covariance,connected,connected,evo_conjTranspose hH,← evo_mul,
    gibbs_evo,gibbs_evo,gibbs_evo]

theorem covariance_deriv (t : ℝ) :
    HasDerivAt (fun s => covariance H A (evo H s B) β)
      (Complex.I * covariance H A (evo H t (H*B-B*H)) β) t := by
  simp only [covariance,← gibbs_centered_mul]
  have h := hasDerivAt_gibbs_obs H β
    ((hasDerivAt_evo H B t).const_mul (centered H β Aᴴ))
  simpa only [evo_smul,Matrix.mul_smul,gibbs_smul] using h

variable [Nonempty ι]

theorem centered_pair (hH : Hᴴ = H) :
    covariance H A B β = gibbs H β ((centered H β A)ᴴ * centered H β B) := by
  have hc : (centered H β A)ᴴ = centered H β Aᴴ := by
    rw [centered,centered,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one,Complex.star_def,gibbs_star H _ _ hH]
  rw [hc,gibbs_centered_mul,covariance,centered,connected,connected,
    Matrix.mul_sub, Matrix.mul_smul,Matrix.mul_one, gibbs_sub,gibbs_smul,
    gibbs_sub,gibbs_smul,gibbs_one H _ hH]
  ring

theorem covariance_cauchy (hH : Hᴴ = H) (t : ℝ) :
    ‖covariance H A (evo H t B) β‖^2 ≤
      (covariance H A A β).re * (covariance H B B β).re := by
  rw [← covariance_evo H B B β hH t,centered_pair H _ _ _ hH,
    centered_pair H A A _ hH,centered_pair H (evo H t B) (evo H t B) _ hH]
  exact gibbs_cauchy _ _ _ _ hH

end Finite

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

/-- The actual connected two-time correlation of the open interval. -/
def openPair (η : Bond d) (β : ℝ) (n : ℕ) (v w : Loc d) (t : ℝ) :=
  covariance (chainH η n) (inBox n 0 v) (evo (chainH η n) t (inBox n 0 w)) β

namespace GibbsLimit

variable (G : GibbsLimit η β)

theorem tendsto_open_static (v w : Loc d) :
    Tendsto (fun n => openPair η β n v w 0) atTop
      (𝓝 ⟪G.form.embed v,G.form.embed w⟫_ℂ) := by
  simpa only [openPair,evo_zero_time,G.inner_embed] using G.converges v w 0

theorem eventually_open_bound (v w : Loc d) :
    ∀ᶠ n : ℕ in atTop, ∀ t, ‖openPair η β n v w t‖ ≤
      ‖G.form.embed v‖ * ‖G.form.embed w‖ + 1 := by
  have h := ((Complex.continuous_re.tendsto _).comp (G.tendsto_open_static v v)).mul
    ((Complex.continuous_re.tendsto _).comp (G.tendsto_open_static w w))
  have hs (x : G.form.H) : ⟪x,x⟫_ℂ = ((‖x‖^2:ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hs,hs] at h
  have ht : Tendsto (fun n => (openPair η β n v v 0).re * (openPair η β n w w 0).re) atTop
      (𝓝 ((‖G.form.embed v‖ * ‖G.form.embed w‖)^2)) := by
    simpa only [Function.comp_def,mul_pow,Complex.ofReal_re] using h
  have hpos : (‖G.form.embed v‖ * ‖G.form.embed w‖)^2 <
      (‖G.form.embed v‖ * ‖G.form.embed w‖ + 1)^2 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    linarith
  filter_upwards [ht.eventually (gt_mem_nhds hpos)] with n hn t
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
  simp only [openPair,evo_zero_time] at hn
  exact (covariance_cauchy _ _ _ _ (chain_Hermitian η n) t).trans hn.le

/-- All local thermal time correlations have the expected finite-chain
limit, for arbitrary fixed real time. -/
theorem tendsto_open_pair (v w : Loc d) (t : ℝ) :
    Tendsto (fun n => openPair η β n v w t) atTop
      (𝓝 ⟪G.form.embed v,G.form.U t (G.form.embed w)⟫_ℂ) := by
  let f (n : ℕ) (w : Loc d) (s : ℝ) := openPair η β n v w s -
    ⟪G.form.embed v,G.form.U s (G.form.embed w)⟫_ℂ
  have hd (w : Loc d) : ∀ᶠ n : ℕ in atTop, ∀ t, HasDerivAt (f n w)
      (Complex.I * f n (η.Kloc w) t) t := by
    filter_upwards [inBox_commutator η w] with n hn t
    unfold f openPair
    rw [mul_sub,hn]
    exact (covariance_deriv _ _ _ _ _).sub (G.form.pair_deriv v w t)
  have hb (w : Loc d) : ∀ᶠ n : ℕ in atTop, ∀ t,
      ‖f n w t‖ ≤ (2*‖G.form.embed v‖+1)*(‖G.form.embed w‖+1) := by
    filter_upwards [G.eventually_open_bound v w] with n hn t
    have h := norm_inner_le_norm (𝕜 := ℂ) (G.form.embed v) (G.form.U t (G.form.embed w))
    rw [G.form.group.norm_map] at h
    refine (norm_sub_le _ _).trans ((add_le_add (hn t) h).trans ?_)
    nlinarith [norm_nonneg (G.form.embed v),norm_nonneg (G.form.embed w)]
  have h₀ (w : Loc d) : Tendsto (fun n => f n w 0) atTop (𝓝 0) := by
    unfold f
    rw [G.form.group.zero,one_apply_eq_self]
    simpa only [sub_self] using (G.tendsto_open_static v w).sub_const ⟪G.form.embed v,G.form.embed w⟫_ℂ
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (by simpa only [norm_zero,f] using (G.form.scalar_limit hd hb h₀ t w).norm)

end GibbsLimit
end Kpz.ThermalTransport
