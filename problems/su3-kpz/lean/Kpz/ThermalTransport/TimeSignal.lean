import Kpz.ThermalTransport.TimeProbe
import Kpz.ThermalTransport.PacketTransfer

/-!
# Finite waves and the spectral mass at a specified momentum

After integrating in time, the squared norm of a wave converges to
the squared norm in the momentum space. The result holds at every
momentum because the input vector is local.
-/

noncomputable section

open Filter Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    (G : GibbsLimit η β)

open MeasureTheory Set

theorem packet_timeSum (x : G.form.H) (k T : ℝ) (N : ℕ) :
    G.equilibrium.packet k N (timeSum G.form.U T x) =
      timeSum G.form.U T (G.equilibrium.packet k N x) :=
  timeSum.commute G.form.group T _ (G.equilibrium.packet_time k N) x

theorem timeSum_limit {v : Loc d} {r : ℕ} (hv : Supported v r) (k T : ℝ) :
    Tendsto (fun N : ℕ =>
      ‖G.equilibrium.packet k N (timeSum G.form.U T (G.form.embed v))‖^2)
      atTop (𝓝 (‖timeSum (G.momentum k).U T ((G.momentum k).embed v)‖^2)) := by
  simp only [G.packet_timeSum]
  simp only [timeSum,integrated_kernel G.form.group,
    integrated_kernel (G.momentum k).group]
  apply squareIntegral_tendsto (B := (G.packetFactor r * ‖G.form.embed v‖)^2)
  · intro n
    exact Complex.continuous_re.comp (continuous_const.inner (G.form.group.cont _))
  · intro t
    rw [G.momentum_evolution]
    exact (Complex.continuous_re.tendsto _).comp
      (G.equilibrium.packet_limit (G.embed_local v) (G.embed_local v) k t)
  · refine Eventually.of_forall fun N u => ?_
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [G.form.group.norm_map,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.packet_of_supported hv k N) _

/-- A large-wave time integral suffices to bound the projection of the
momentum vector. -/
theorem timeSum_project {v : Loc d} {r : ℕ} (hv : Supported v r)
    {k T w D : ℝ} (hT : 0 ≤ T) (hw : 0 ≤ w) (ht : T*w ≤ 1/2)
    (hb : ∀ᶠ N in atTop,
      ‖G.equilibrium.packet k N (timeSum G.form.U T (G.form.embed v))‖ ≤ D) :
    T * ‖(G.momentum k).P (Icc (-w) w) ((G.momentum k).embed v)‖ ≤ 2 * D := by
  have hD := (norm_nonneg _).trans hb.exists.choose_spec
  have hu := le_of_tendsto (G.timeSum_limit hv k T)
    (hb.mono fun n hn => pow_le_pow_left₀ (norm_nonneg _) hn 2)
  exact (timeSum.projection (G.momentum k).group (G.momentum k).spectral hT hw ht _).trans
    (mul_le_mul_of_nonneg_left (le_of_sq_le_sq hu hD) (by norm_num))

theorem currentMass_eq (q : One d) (hc : η.Conserves q) (hp : 0 < G.susceptibility q)
    (k w : ℝ) :
    (G.charge q hc hp).spectrum.currentMass k w =
      (G.susceptibility q)⁻¹ *
        ‖(G.momentum k).P (Icc (-w) w) ((G.momentum k).embed (spinCurrent η q))‖^2 := by
  rw [Spectrum.currentMass,← G.current_measure,Measure.real,
    (G.momentum k).spectral.sm_apply _ measurableSet_Icc,ENNReal.toReal_ofReal (sq_nonneg _),
    normalized,LinearMap.smul_apply,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),mul_pow,inv_pow,Real.sq_sqrt hp.le]

end Kpz.ThermalTransport.GibbsLimit
