import Kpz.ThermalTransport.Momentum
import Kpz.ThermalTransport.AnalyticLimit

/-!
# The evolution on a thermal momentum space

A Cauchy-Schwarz estimate on finite Fourier waves bounds the dynamic
pairing by the static momentum norms. Both the Fourier series and the
evolved inner product on the momentum Hilbert space then obey the same
analytic hierarchy of derivatives with identical initial values.
-/

noncomputable section

open Kpz.Setting Filter
open scoped InnerProductSpace Topology ComplexConjugate

namespace Kpz.ThermalTransport

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {v w : H}

omit [CompleteSpace H] in
private theorem norm_self (u : H) : ‖⟪u,u⟫_ℂ‖ = ‖u‖^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  simp

theorem Equilibrium.phi_cauchy (hv : v ∈ E.core) (hw : w ∈ E.core) (k t : ℝ) :
    ‖E.phi v w k t‖ ^ 2 ≤ ‖E.phi v v k 0‖ * ‖E.phi w w k 0‖ := by
  refine le_of_tendsto_of_tendsto' ((E.wave_limit hv hw k t).norm.pow 2)
    ((E.wave_limit hv hv k 0).norm.mul (E.wave_limit hw hw k 0).norm) fun N => ?_
  rw [E.time_zero,E.time_zero,norm_div,norm_div,norm_div,norm_self,norm_self,
    div_pow,div_mul_div_comm,← sq,← mul_pow]
  have h := norm_inner_le_norm (𝕜 := ℂ) (E.wave v k N) (E.U t (E.wave w k N))
  rw [E.group.norm_map] at h
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (sq_nonneg _)

theorem Equilibrium.phi_smul (v w : H) (k t : ℝ) (z : ℂ) :
    E.phi v (z • w) k t = z * E.phi v w k t := by
  unfold Equilibrium.phi
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [map_smul,map_smul,inner_smul_right]
  ring

end General

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}

theorem InvariantForm.pair_deriv (F : InvariantForm η) (v w : Loc d) (t : ℝ) :
    HasDerivAt (fun s => ⟪F.embed v,F.U s (F.embed w)⟫_ℂ)
      (Complex.I * ⟪F.embed v,F.U t (F.embed (η.Kloc w))⟫_ℂ) t := by
  simpa only [inner_zero_left,add_zero,map_smul,inner_smul_right] using
    (hasDerivAt_const t (F.embed v)).inner ℂ (F.deriv w t)

namespace GibbsLimit

variable {f : Yangian.One d} (G : GibbsLimit η β f)

theorem dynamic_cauchy (k t : ℝ) (v w : Loc d) :
    ‖G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t‖ ≤
      ‖(G.momentum k).embed v‖ * ‖(G.momentum k).embed w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,← norm_self ((G.momentum k).embed v),
    ← norm_self ((G.momentum k).embed w),
    G.momentum_inner,G.momentum_inner]
  exact G.equilibrium.phi_cauchy (G.embed_local v) (G.embed_local w) k t

theorem dynamic_deriv (k t : ℝ) (v w : Loc d) :
    HasDerivAt (G.equilibrium.phi (G.form.embed v) (G.form.embed w) k)
      (Complex.I * G.equilibrium.phi (G.form.embed v) (G.form.embed (η.Kloc w)) k t) t := by
  rw [← Equilibrium.phi_smul]
  exact G.equilibrium.deriv_right (G.embed_local v) (G.embed_local w)
    (G.form.core.smul_mem _ (G.embed_local (η.Kloc w))) (G.form.deriv w) k t

/-- The Hamiltonian of the completed momentum space represents the
spatial Fourier transform of the physical time evolution. -/
theorem momentum_evolution (k t : ℝ) (v w : Loc d) :
    ⟪(G.momentum k).embed v,(G.momentum k).U t ((G.momentum k).embed w)⟫_ℂ =
      G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t := by
  let F := G.momentum k
  let f (_ : ℕ) (w : Loc d) (t : ℝ) :=
    ⟪F.embed v,F.U t (F.embed w)⟫_ℂ - G.equilibrium.phi (G.form.embed v) (G.form.embed w) k t
  have hd (w : Loc d) : ∀ᶠ n : ℕ in atTop, ∀ t, HasDerivAt (f n w)
      (Complex.I * f n (η.Kloc w) t) t := by
    filter_upwards with n t
    unfold f
    rw [mul_sub]
    exact (F.pair_deriv v w t).sub (G.dynamic_deriv k t v w)
  have hb (w : Loc d) : ∀ᶠ n : ℕ in atTop, ∀ t,
      ‖f n w t‖ ≤ (2*‖F.embed v‖) * (‖F.embed w‖+1) := by
    filter_upwards with n t
    have h := norm_inner_le_norm (𝕜 := ℂ) (F.embed v) (F.U t (F.embed w))
    rw [F.group.norm_map] at h
    refine (norm_sub_le _ _).trans ((add_le_add h (G.dynamic_cauchy k t v w)).trans ?_)
    change ‖F.embed v‖ * ‖F.embed w‖ + ‖F.embed v‖ * ‖F.embed w‖ ≤ _
    nlinarith [norm_nonneg (F.embed v)]
  have h₀ (w : Loc d) : Tendsto (fun n : ℕ => f n w 0) atTop (𝓝 0) := by
    unfold f
    rw [F.group.zero,one_apply_eq_self]
    have hi : ⟪F.embed v,F.embed w⟫_ℂ = _ := G.momentum_inner k v w
    rw [hi,sub_self]
    exact tendsto_const_nhds
  have h := F.scalar_limit hd hb h₀ t w
  exact sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds (x := f 0 w t)) h)

end GibbsLimit
end Kpz.ThermalTransport
