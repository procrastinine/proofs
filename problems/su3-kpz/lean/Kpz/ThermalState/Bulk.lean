import Kpz.ThermalState.Window

/-!
# Static Gibbs pairing on all local observables

Fix the supports of two local observables. For a large enough box,
both can be obtained from fixed finite matrices by the same embedding.
Multiplication and the adjoint are preserved, so the connected
pairing has a common limit for every fixed choice of box centre.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

open Kpz.Rows Kpz.Experiment
variable {r l : ℕ}

theorem pad_frame {v : Hs d} (hv : v ∈ HL (Iv (-(r:ℤ)) (2*r+1))) (x : ℤ)
    (hl : x - ((n:ℤ)+1) + l = -(r:ℤ)) :
    padL d 0 (edges n+1) l (2*r+1) (toMat (-(r:ℤ)) (2*r+1) v) =
      toMat (x - ((n:ℤ)+1)) (edges n+1) v := by
  rw [← Bond.padL_shift 0 (x-((n:ℤ)+1)), zero_add, padL_apply, hl, emb_eq_of_mem hv]

theorem frame_tendsto (η : Bond d) (β : ℝ) (A : Obs d (2*r+1)) (x : ℤ) (f : ℕ → ℂ)
    (hf : ∀ n l : ℕ, x - ((n:ℤ)+1) + l = -(r:ℤ) → l + (2*r+1) ≤ edges n+1 →
      f n = gibbs (chainH η n) β (padL d 0 (edges n+1) l (2*r+1) A)) :
    Tendsto f atTop (𝓝 (bulkValue η β A)) := by
  apply bulk_tendsto
  intro c
  filter_upwards [eventually_ge_atTop (x.natAbs+r+c)] with i hi
  let u := ((i:ℤ)+1-x-r).toNat
  let v := ((i:ℤ)+1+x-r).toNat
  have hs : u+2*r+v = edges i := by unfold edges u v; omega
  refine ⟨u,v, by unfold u; omega, by unfold v; omega, ?_⟩
  rw [window_eq η β A hs]
  exact hf i u (by unfold u; omega) (by omega)

theorem pad_adjoint (h : l + r ≤ n) (A : Obs d r) :
    padL d 0 n l r Aᴴ = (padL d 0 n l r A)ᴴ := by
  exact map_star (padStar h 0) A

private theorem common_frame (v w : Loc d) :
    ∃ r : ℕ, (v : Hs d) ∈ HL (Iv (-(r:ℤ)) (2*r+1)) ∧
      (w : Hs d) ∈ HL (Iv (-(r:ℤ)) (2*r+1)) := by
  obtain ⟨s,hs⟩ := v.2
  obtain ⟨t,ht⟩ := w.2
  refine ⟨s+t, HL_mono (Iv_subset ?_ ?_) hs, HL_mono (Iv_subset ?_ ?_) ht⟩
  all_goals omega

/-- The connected Gibbs form has a thermodynamic limit on all local
observables, independent of the fixed centre of the exhausting boxes. -/
theorem exists_connected_limit (η : Bond d) (β : ℝ) (v w : Loc d) :
    ∃ z : ℂ, ∀ x : ℤ, Tendsto (fun n =>
      connected (chainH η n) β (toMat (x - ((n:ℤ)+1)) (edges n+1) (v : Hs d))ᴴ
        (toMat (x - ((n:ℤ)+1)) (edges n+1) (w : Hs d))) atTop (𝓝 z) := by
  obtain ⟨r,hv,hw⟩ := common_frame v w
  let A := toMat (-(r:ℤ)) (2*r+1) (v : Hs d)
  let D := toMat (-(r:ℤ)) (2*r+1) (w : Hs d)
  refine ⟨bulkValue η β (Aᴴ * D) - bulkValue η β Aᴴ * bulkValue η β D, fun x => ?_⟩
  let X := fun n : ℕ => toMat (x - ((n:ℤ)+1)) (edges n+1) (v : Hs d)
  let Y := fun n : ℕ => toMat (x - ((n:ℤ)+1)) (edges n+1) (w : Hs d)
  have hx : Tendsto (fun n => gibbs (chainH η n) β (X n)ᴴ) atTop (𝓝 (bulkValue η β Aᴴ)) := by
    refine frame_tendsto η β Aᴴ x _ fun n l hl h => ?_
    rw [pad_adjoint h, show padL d 0 (edges n+1) l (2*r+1) A = X n from pad_frame hv x hl]
  have hy : Tendsto (fun n => gibbs (chainH η n) β (Y n)) atTop (𝓝 (bulkValue η β D)) := by
    refine frame_tendsto η β D x _ fun n l hl _ => ?_
    rw [show padL d 0 (edges n+1) l (2*r+1) D = Y n from pad_frame hw x hl]
  have hxy : Tendsto (fun n => gibbs (chainH η n) β ((X n)ᴴ * Y n)) atTop
      (𝓝 (bulkValue η β (Aᴴ * D))) := by
    refine frame_tendsto η β (Aᴴ * D) x _ fun n l hl h => ?_
    rw [padL_mul h, pad_adjoint h,
      show padL d 0 (edges n+1) l (2*r+1) A = X n from pad_frame hv x hl,
      show padL d 0 (edges n+1) l (2*r+1) D = Y n from pad_frame hw x hl]
  exact hxy.sub (hx.mul hy)

end Kpz.ThermalState
