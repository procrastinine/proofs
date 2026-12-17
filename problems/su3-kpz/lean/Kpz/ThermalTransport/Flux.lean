import Kpz.ThermalTransport.Lift
import Kpz.ThermalCurrent.Cut

/-!
# Transport through a cut after resolving momentum

A physical time derivative need not be a local observable. Integrating
first allows the equation to pass to the momentum space by dominated
convergence of scalar pairings. The required majorants come from
unitarity and convergence of the two packet norms. Differentiating the
resulting vector identity recovers the strong derivative.
-/

noncomputable section

open Filter MeasureTheory Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {G : GibbsLimit η β} {k : ℝ} {σ : Sampling}
    {v w : G.form.H} {x y : (G.momentum k).H}

theorem Resolves.derivative (hv : G.Resolves k σ v x) (hw : G.Resolves k σ w y)
    (hd : ∀ t, HasDerivAt (fun u => G.form.U u v) (G.form.U t w) t) (t : ℝ) :
    HasDerivAt (fun u => (G.momentum k).U u x) ((G.momentum k).U t y) t := by
  let F := G.momentum k
  let P (j : ℕ) := G.equilibrium.packet k (σ.index j)
  have hc := F.group.cont y
  have he (s : ℝ) : F.U s x - x = ∫ u in (0:ℝ)..s, F.U u y := by
    refine ext_inner_left ℂ fun z => DenseRange.induction_on F.dense z
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
    intro a
    let A := G.form.embed a
    let Z := F.embed a
    have hA : G.Resolves k σ A Z := G.resolves_embed k σ a
    let f (j : ℕ) (u : ℝ) := ⟪P j A,P j (G.form.U u w)⟫_ℂ
    have hcont (j : ℕ) : Continuous (f j) :=
      continuous_const.inner ((P j).continuous.comp (G.form.group.cont w))
    have hi (j : ℕ) : ∫ u in (0:ℝ)..s, f j u =
        ⟪P j A,P j (G.form.U s v)⟫_ℂ - ⟪P j A,P j v⟫_ℂ := by
      have hder (u : ℝ) : HasDerivAt (fun r => ⟪P j A,P j (G.form.U r v)⟫_ℂ) (f j u) u := by
        have h := ((P j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hd u)
        simpa [Function.comp_def,f] using (hasDerivAt_const u (P j A)).inner ℂ h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u)
        ((hcont j).intervalIntegrable 0 s),G.form.group.zero,one_apply_eq_self]
    have ht : Tendsto (fun j => ∫ u in (0:ℝ)..s, f j u) atTop
        (𝓝 (∫ u in (0:ℝ)..s, ⟪Z,F.U u y⟫_ℂ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (‖Z‖+1)*(‖y‖+1)) (Eventually.of_forall fun j =>
          (hcont j).aestronglyMeasurable) ?_ intervalIntegrable_const
          (ae_of_all _ fun u _ => hA.inner (hw.time u))
      filter_upwards [hA.norm.eventually (gt_mem_nhds (lt_add_one ‖Z‖)),
        hw.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))] with j hj hwj
      refine ae_of_all _ fun u _ => (norm_inner_le_norm _ _).trans
        (mul_le_mul hj.le ?_ (norm_nonneg _) (by positivity))
      change ‖G.equilibrium.packet _ _ (G.equilibrium.U u _)‖ ≤ _
      rw [Equilibrium.packet_time,G.equilibrium.group.norm_map]
      exact hwj.le
    have hcomm : (∫ u in (0:ℝ)..s, ⟪Z,F.U u y⟫_ℂ) = ⟪Z,∫ u in (0:ℝ)..s, F.U u y⟫_ℂ :=
      (innerSL ℂ Z).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 s)
    simp_rw [hi,hcomm] at ht
    rw [inner_sub_right]
    exact tendsto_nhds_unique ((hA.inner (hv.time s)).sub (hA.inner hv)) ht
  have eq : (fun s => F.U s x) = fun s => (∫ u in (0:ℝ)..s, F.U u y) + x :=
    funext fun s => (sub_eq_iff_eq_add.mp (he s))
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const x

/-- The physical current with the normalization used in the spectral laws. -/
def normalizedCurrent (G : GibbsLimit η β) (q : One d) : G.form.H :=
  (((Real.sqrt (G.susceptibility q))⁻¹:ℝ):ℂ) • G.form.embed (spinCurrent η q)

theorem resolves_current (G : GibbsLimit η β) (q : One d) (k : ℝ) (σ : Sampling) :
    G.Resolves k σ (G.normalizedCurrent q) (G.normalized q k (spinCurrent η q)) :=
  (G.resolves_embed k σ (spinCurrent η q)).smul _

/-- A physical cut satisfying the spatial covariance needed to pass to
each momentum space. Its transported spin need only belong to the
completed physical Hilbert space. -/
structure PhysicalCut (G : GibbsLimit η β) (q : One d)
    extends Cut G.form.U (G.normalizedCurrent q) where
  spatial : ∀ n v, G.form.T n (T v) = T (G.form.T n v)

variable {q : One d}

namespace PhysicalCut

/-- The lifted cut together with the two identifications used in the
packet norm and overlap estimates. -/
structure At (R : G.PhysicalCut q) (k : ℝ) (σ : Sampling) where
  lift : G.Lift k σ R.T
  b : (G.momentum k).H
  spin : G.Resolves k σ R.b b

def At.cut {R : G.PhysicalCut q} (A : R.At k σ) :
    Cut (G.momentum k).U (G.normalized q k (spinCurrent η q)) where
  T := A.lift.op
  b := A.b
  contraction := A.lift.contraction
  commute := A.lift.commute R.commute
  flux := A.spin.derivative
    ((A.lift.act (G.resolves_current q k σ)).sub (G.resolves_current q k σ)) R.flux

end PhysicalCut

end Kpz.ThermalTransport.GibbsLimit
