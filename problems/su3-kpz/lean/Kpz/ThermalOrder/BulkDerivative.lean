import Kpz.ThermalOrder.FieldWindow
import Kpz.ThermalOrder.SiteResponse

/-!
# Differentiating the bulk magnetization

For a commuting variation of the field, exponential clustering gives a
summable majorant for all the terms in the derivative. Taking the joint
limit identifies this derivative with the spatial susceptibility.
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

variable {y : ℝ}

def totalResponse (η : Bond d) (β : ℝ) (ψ q p : One d) (n : ℕ) : ℝ :=
  (connected (fieldEnergy η β ψ (edges n)) 1 (loc (middle n).castSucc q)
    (∑ i : Fin (edges n+1), loc i p)).re

theorem joint_total (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (hq : qᴴ = q) (G : GibbsLimit η β (vary ψ p y)) :
    Tendsto (fun z : ℕ × ℝ => totalResponse η β (vary ψ p z.2) q p z.1)
      (atTop ×ˢ 𝓝 y) (𝓝 (covariance₀ G q p)) := by
  obtain ⟨b,hb,hd⟩ := pair_bound η β q p
  unfold totalResponse covariance₀
  simp_rw [← pair_sum]
  refine tendsto_tsum_of_dominated_convergence hb (fun x => ?_)
    (Eventually.of_forall fun z => hd (vary_admissible hψ hp z.2) β le_rfl z.1)
  have h := Complex.continuous_re.continuousAt.tendsto.comp (joint_covariance hψ hp hc G (spinDensity q)
    (Kpz.ThermalTransport.translate x (spinDensity p)))
  apply h.congr'
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop x.natAbs)] with z hz
  obtain ⟨j,hj,he⟩ := inBox_spin_at p x z.1 hz
  have hj' : (j.val:ℤ) = z.1+1+x := by
    rw [offset,show (middle z.1).castSucc.val = z.1+1 by rfl] at hj
    push_cast at hj
    omega
  simp only [Function.comp_def]
  rw [pair,← hj',spinAt_loc,covariance,he,inBox_spin,conjTranspose_loc,hq]

theorem bulk_derivative (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (hq : qᴴ = q) (G : GibbsLimit η β (vary ψ p y)) :
    HasDerivAt (fun u => (bulkMean η β (vary ψ p u) q).re) (covariance₀ G q p) y := by
  apply derivative_of_joint_limit
    (f:=fun n u => (gibbs (fieldEnergy η β (vary ψ p u) (edges n)) 1
      (loc (middle n).castSucc q)).re)
    (df:=fun n u => totalResponse η β (vary ψ p u) q p n)
  · exact fun n t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (finite_derivative (β:=β) hψ hp hc (loc (middle n).castSucc q) t)
  · exact fun u => Complex.continuous_re.continuousAt.tendsto.comp (tendsto_bulkMean (β:=β) (vary_admissible hψ hp u) q)
  · exact joint_total hψ hp hc hq G


/-- The static covariance of the two charges per site in a specified field. -/
def chi (hψ : Admissible η ψ) (β : ℝ) (q p : One d) :=
  covariance₀ (GibbsLimit.polar η β hψ.conserved hψ.herm) q p

theorem total_limit (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (hq : qᴴ = q) :
    Tendsto (totalResponse η β ψ q p) atTop (𝓝 (chi hψ β q p)) := by
  have hv := vary_admissible hψ hp 0
  have h := (joint_total hψ hp hc hq
    (GibbsLimit.polar η β hv.conserved hv.herm)).comp
    (show Tendsto (fun n : ℕ => (n,(0:ℝ))) atTop (atTop ×ˢ 𝓝 (0:ℝ)) from
      tendsto_id.prodMk tendsto_const_nhds)
  change Tendsto _ _ (𝓝 (chi hv β q p)) at h
  simpa only [Function.comp_def,vary_zero] using h

theorem chi_bound (η : Bond d) (β : ℝ) (q : One d) (hq : qᴴ = q) (hp : Admissible η p) :
    ∃ C : ℝ, ∀ {ψ : One d} (hψ : Admissible η ψ), Commute p ψ →
      ∀ s : ℝ, |s| ≤ |β| → ‖chi hψ s q p‖ ≤ C := by
  obtain ⟨b,hb,hd⟩ := pair_bound η β q p
  refine ⟨∑' x, b x,fun {ψ} hψ hc s hs => le_of_tendsto
    (total_limit (β:=s) hψ hp hc hq).norm (Eventually.of_forall fun n => ?_)⟩
  have h := hd hψ s hs n
  have hu := Summable.of_nonneg_of_le (fun x => norm_nonneg _) h hb
  rw [totalResponse,← pair_sum]
  exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum h hb)

theorem chi_measurable (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (hq : qᴴ = q) : Measurable (fun s : ℝ => chi hψ s q p) := by
  refine measurable_of_tendsto_metrizable (f:=fun n s => totalResponse η s ψ q p n)
    (fun n => ?_) (tendsto_pi_nhds.mpr fun s => total_limit hψ hp hc hq)
  have h (A : Obs d (edges n+1)) :
      Continuous (fun s : ℝ => gibbs (fieldEnergy η s ψ (edges n)) 1 A) :=
    continuous_iff_continuousAt.mpr fun t => (field_derivative hψ A t).continuousAt
  exact (Complex.continuous_re.comp ((h _).sub ((h _).mul (h _)))).measurable

end Boundary

end Kpz.ThermalOrder
