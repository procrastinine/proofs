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

theorem field_frame (η : Bond d) (β : ℝ) {f : One d} (hf : η.Conserves f) (hh : fᴴ = f) (A : Obs d (2*r+1)) (x : ℤ) (g : ℕ → ℂ)
    (hg : ∀ n l : ℕ, x - ((n:ℤ)+1) + l = -(r:ℤ) → l + (2*r+1) ≤ edges n+1 →
      g n = gibbs (fieldEnergy η β f (edges n)) 1 (padL d 0 (edges n+1) l (2*r+1) A)) :
    Tendsto g atTop (𝓝 (fieldValue η β f A)) := by
  apply field_tendsto η β A hf hh
  intro c
  filter_upwards [eventually_ge_atTop (x.natAbs+r+c)] with i hi
  let u := ((i:ℤ)+1-x-r).toNat
  let v := ((i:ℤ)+1+x-r).toNat
  have hs : u+2*r+v = edges i := by unfold edges u v; omega
  refine ⟨u,v, by unfold u; omega, by unfold v; omega, ?_⟩
  rw [fieldWindow_eq η β f A hs]
  exact hg i u (by unfold u; omega) (by omega)

theorem frame_tendsto (η : Bond d) (β : ℝ) (A : Obs d (2*r+1)) (x : ℤ) (f : ℕ → ℂ)
    (hf : ∀ n l : ℕ, x - ((n:ℤ)+1) + l = -(r:ℤ) → l + (2*r+1) ≤ edges n+1 →
      f n = gibbs (chainH η n) β (padL d 0 (edges n+1) l (2*r+1) A)) :
    Tendsto f atTop (𝓝 (bulkValue η β A)) := by
  rw [← fieldValue_zero]
  refine field_frame η β (conserves_zero η) conjTranspose_zero A x f fun n l h₁ h₂ => ?_
  rw [fieldEnergy_zero, gibbs_scale]
  exact hf n l h₁ h₂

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

/-- With or without a field, the connected Gibbs form has a thermodynamic limit on all local
observables, independent of the fixed centre of the exhausting boxes. -/
theorem exists_connected_limit (η : Bond d) (β : ℝ) {f : One d} (hf : η.Conserves f) (hh : fᴴ = f) (v w : Loc d) :
    ∃ z : ℂ, ∀ x : ℤ, Tendsto (fun n =>
      connected (fieldEnergy η β f (edges n)) 1 (toMat (x - ((n:ℤ)+1)) (edges n+1) (v : Hs d))ᴴ
        (toMat (x - ((n:ℤ)+1)) (edges n+1) (w : Hs d))) atTop (𝓝 z) := by
  obtain ⟨r,hv,hw⟩ := common_frame v w
  let A := toMat (-(r:ℤ)) (2*r+1) (v : Hs d)
  let D := toMat (-(r:ℤ)) (2*r+1) (w : Hs d)
  refine ⟨fieldValue η β f (Aᴴ * D) - fieldValue η β f Aᴴ * fieldValue η β f D, fun x => ?_⟩
  let X := fun n : ℕ => toMat (x - ((n:ℤ)+1)) (edges n+1) (v : Hs d)
  let Y := fun n : ℕ => toMat (x - ((n:ℤ)+1)) (edges n+1) (w : Hs d)
  have hx : Tendsto (fun n => gibbs (fieldEnergy η β f (edges n)) 1 (X n)ᴴ) atTop (𝓝 (fieldValue η β f Aᴴ)) := by
    refine field_frame η β hf hh Aᴴ x _ fun n l hl h => ?_
    rw [pad_adjoint h, show padL d 0 (edges n+1) l (2*r+1) A = X n from pad_frame hv x hl]
  have hy : Tendsto (fun n => gibbs (fieldEnergy η β f (edges n)) 1 (Y n)) atTop (𝓝 (fieldValue η β f D)) := by
    refine field_frame η β hf hh D x _ fun n l hl _ => ?_
    rw [show padL d 0 (edges n+1) l (2*r+1) D = Y n from pad_frame hw x hl]
  have hxy : Tendsto (fun n => gibbs (fieldEnergy η β f (edges n)) 1 ((X n)ᴴ * Y n)) atTop
      (𝓝 (fieldValue η β f (Aᴴ * D))) := by
    refine field_frame η β hf hh (Aᴴ * D) x _ fun n l hl h => ?_
    rw [padL_mul h, pad_adjoint h,
      show padL d 0 (edges n+1) l (2*r+1) A = X n from pad_frame hv x hl,
      show padL d 0 (edges n+1) l (2*r+1) D = Y n from pad_frame hw x hl]
  exact hxy.sub (hx.mul hy)

end Kpz.ThermalState
