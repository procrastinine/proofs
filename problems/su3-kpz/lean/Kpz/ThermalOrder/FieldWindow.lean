import Kpz.ThermalOrder.FieldVariation

/-!
# Joint convergence of local expectations

For a conserved field, the bound on the influence of the ends is
independent of the strength of the field. Uniform convergence on a
fixed interval of sites then allows both the field and the volume
to vary in the limit of the connected pairing.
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

open Kpz.CurrentBound Kpz.Rows Kpz.Experiment

variable {r : ℕ} {y : ℝ}

theorem joint_frame (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (A : Obs d (2*r+1)) (Y : ∀ n : ℕ, Obs d (edges n+1))
    (hY : ∀ n l : ℕ, 0 - ((n:ℤ)+1) + l = -(r:ℤ) → l+(2*r+1) ≤ edges n+1 →
      Y n = padL d 0 (edges n+1) l (2*r+1) A) :
    Tendsto (fun z : ℕ × ℝ => gibbs (fieldEnergy η β (vary ψ p z.2) (edges z.1)) 1 (Y z.1))
      (atTop ×ˢ 𝓝 y) (𝓝 (fieldValue η β (vary ψ p y) A)) := by
  have h : TendstoUniformly
      (fun (z : ℕ × ℝ) (u : ℝ) => gibbs (fieldEnergy η β (vary ψ p u) (edges z.1)) 1 (Y z.1))
      (fun u => fieldValue η β (vary ψ p u) A) (atTop ×ˢ 𝓝 y) := by
    obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    obtain ⟨t,ht⟩ := B.eventually_small (2*B.change*‖A‖) hε
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (r+3*t+2))] with z hz u
    change r+3*t+2 ≤ z.1 at hz
    let l := z.1+1-r
    have hs : l+2*r+l = edges z.1 := by unfold l edges; omega
    have hv := vary_admissible hψ hp u
    rw [dist_comm,dist_eq_norm,hY z.1 l (by unfold l; omega) (by omega),
      ← fieldWindow_eq η β _ A hs]
    exact lt_of_mul_lt_mul_right
      ((fieldWindow_error η β A hv.conserved hv.herm B le_rfl
        (by unfold l; omega : 3*t+2 ≤ l) (by unfold l; omega : 3*t+1 ≤ l)).trans_lt ht)
      (pow_nonneg B.qpos.le _)
  refine h.tendsto_comp (h.continuous ?_).continuousAt tendsto_snd
  exact (Eventually.of_forall fun (z : ℕ × ℝ) => continuous_iff_continuousAt.mpr fun u =>
    (finite_derivative (β:=β) hψ hp hc (Y z.1) u).continuousAt).frequently

theorem joint_covariance (hψ : Admissible η ψ) (hp : Admissible η p) (hc : Commute p ψ)
    (G : GibbsLimit η β (vary ψ p y)) (v w : Loc d) :
    Tendsto (fun z : ℕ × ℝ => covariance (fieldEnergy η β (vary ψ p z.2) (edges z.1))
      (inBox z.1 0 v) (inBox z.1 0 w) 1) (atTop ×ˢ 𝓝 y) (𝓝 (G.Q v w)) := by
  obtain ⟨s,hs⟩ := v.2
  obtain ⟨t,ht⟩ := w.2
  let r := s+t
  have hv : (v : Hs d) ∈ HL (Iv (-(r:ℤ)) (2*r+1)) :=
    HL_mono (Iv_subset (by unfold r; omega) (by unfold r; omega)) hs
  have hw : (w : Hs d) ∈ HL (Iv (-(r:ℤ)) (2*r+1)) :=
    HL_mono (Iv_subset (by unfold r; omega) (by unfold r; omega)) ht
  let A := toMat (-(r:ℤ)) (2*r+1) (v : Hs d)
  let D := toMat (-(r:ℤ)) (2*r+1) (w : Hs d)
  have hx := joint_frame (y:=y) (β:=β) (r:=r) hψ hp hc Aᴴ (fun n => (inBox n 0 v)ᴴ)
    (fun n l hl h => by rw [pad_adjoint h]; unfold A; rw [pad_frame hv 0 hl]; rfl)
  have hy := joint_frame (y:=y) (β:=β) (r:=r) hψ hp hc D (fun n => inBox n 0 w)
    (fun n l hl _ => (pad_frame (n:=n) hw 0 hl).symm)
  have hxy := joint_frame (y:=y) (β:=β) (r:=r) hψ hp hc (Aᴴ * D)
    (fun n => (inBox n 0 v)ᴴ * inBox n 0 w)
    (fun n l hl h => by
      rw [padL_mul h,pad_adjoint h]
      unfold A D
      rw [pad_frame hv 0 hl,pad_frame hw 0 hl]
      rfl)
  have h := hxy.sub (hx.mul hy)
  have hlim := h.comp
    (show Tendsto (fun n : ℕ => (n,y)) atTop (atTop ×ˢ 𝓝 y) from
      tendsto_id.prodMk tendsto_const_nhds)
  have h0 := G.limit v w 0
  unfold covariance connected at h0
  simp only [Function.comp_def] at hlim
  have e := tendsto_nhds_unique h0 hlim
  rw [e]
  unfold covariance connected
  exact h

end Boundary

end Kpz.ThermalOrder
