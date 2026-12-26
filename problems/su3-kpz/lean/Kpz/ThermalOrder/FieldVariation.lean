import Kpz.ThermalOrder.EndMean
import Kpz.ThermalOrder.Comparison
import Kpz.ThermalHierarchy.Tilt

/-!
# A conserved field as a parameter

When a field changes along a commuting charge, the derivative of any local
expectation is its connected correlation with the total charge. To retain
this formula on an infinite chain it suffices to have a joint limit as
the volume increases and the parameter tends to the point of interest.
-/

noncomputable section

open Matrix Finset Filter MeasureTheory Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState Kpz.ThermalTransport
open Kpz.Yangian (One Two Invariant Test)
open Kpz.ThermalState.Block (sumSpin)
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.ThermalOrder

variable {d n : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {ψ p q : One d}

namespace Boundary

open Kpz.ThermalHierarchy

def vary (ψ p : One d) (u : ℝ) : One d := ψ + (u:ℂ) • p

omit [NeZero d] in
@[simp] theorem vary_zero (ψ p : One d) : vary ψ p 0 = ψ := by simp [vary]

theorem vary_admissible (hψ : Admissible η ψ) (hp : Admissible η p) (u : ℝ) :
    Admissible η (vary ψ p u) := by
  refine ⟨?_,conserves_add hψ.conserved (conserves_smul _ hp.conserved)⟩
  simp [vary,hψ.herm,hp.herm]

omit [NeZero d] in
theorem vary_commute (hc : Commute q ψ) (he : Commute q p) (u : ℝ) :
    Commute q (vary ψ p u) := hc.add_right (he.smul_right _)

theorem vary_energy (η : Bond d) (β : ℝ) (ψ p : One d) (u : ℝ) (n : ℕ) :
    fieldEnergy η β (vary ψ p u) n =
      tilt (fieldEnergy η β ψ n) 1 (∑ i : Fin (n+1), loc i p) (-u) := by
  simp only [fieldEnergy,vary,tilt,Kpz.Lax.loc_add,Kpz.Lax.loc_smul,
    sum_add_distrib,← Finset.smul_sum,one_smul,neg_smul]
  rw [Complex.coe_smul]
  abel

theorem finite_derivative (hψ : Admissible η ψ) (hp : Admissible η p)
    (hc : Commute p ψ) (A : Obs d (n+1)) (u : ℝ) :
    HasDerivAt (fun t : ℝ => gibbs (fieldEnergy η β (vary ψ p t) n) 1 A)
      (connected (fieldEnergy η β (vary ψ p u) n) 1 A (∑ i : Fin (n+1), loc i p)) u := by
  let Q := ∑ i : Fin (n+1), loc i p
  have hQ : Qᴴ = Q := by simp only [Q,conjTranspose_sum,conjTranspose_loc,hp.herm]
  have h := (tilt_mean_deriv 1 (hψ.exponent β n) hQ
    (hψ.total hp.conserved hc β n) A (-u)).scomp u (hasDerivAt_id' u).neg
  simp only [Function.comp_def,neg_smul,one_smul,neg_neg,Q,← vary_energy] at h
  refine h.congr_deriv ?_
  have ht := (vary_admissible hψ hp u).total hp.conserved (vary_commute hc (.refl p) u) β n
  rw [connected,connected,gibbs_cycle _ _ _ _ ht,mul_comm]

theorem derivative_of_joint_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {y : ℝ} {df : ℕ → ℝ → ℝ} {a : ℝ}
    (hf : ∀ n t, HasDerivAt (f n) (df n t) t)
    (hg : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)))
    (ha : Tendsto (fun z : ℕ × ℝ => df z.1 z.2) (atTop ×ˢ 𝓝 y) (𝓝 a)) :
    HasDerivAt g a y := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp (Metric.tendsto_nhds.mp ha ε he)
  obtain ⟨δ,hd,ht'⟩ := Metric.mem_nhds_iff.mp ht
  have he' : ∀ᶠ u in 𝓝 (0:ℝ), y + u ∈ Metric.ball y δ :=
    (show Tendsto (fun u => y + u) (𝓝 0) (𝓝 y) by
      simpa using (tendsto_const_nhds (x:=y)).add (show Tendsto (fun z : ℝ => z) (𝓝 0) (𝓝 0) from tendsto_id))
      (Metric.ball_mem_nhds y hd)
  filter_upwards [he'] with u hu
  apply le_of_tendsto (((hg (y+u)).sub (hg y)).sub (tendsto_const_nhds (x:=u • a))).norm
  filter_upwards [hs] with n hn
  have h := (convex_ball y δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun v => f n v - v*a) (f':=fun v => df n v - a) (C:=ε)
    (fun v _ => (by simpa only [Pi.sub_def,one_mul] using (hf n v).sub ((hasDerivAt_id' v).mul_const a) :
      HasDerivAt (fun v => f n v - v*a) (df n v - a) v).hasDerivWithinAt)
    (fun v hv => by
      rw [← dist_eq_norm]
      exact (show dist (df n v) a < ε from hst (a:=(n,v)) ⟨hn,ht' hv⟩).le)
    (Metric.mem_ball_self hd) hu
  rw [add_sub_cancel_left,show f n (y+u)-(y+u)*a-(f n y-y*a) = f n (y+u)-f n y-u • a
    by rw [smul_eq_mul]; ring] at h
  exact h

end Boundary

end Kpz.ThermalOrder
