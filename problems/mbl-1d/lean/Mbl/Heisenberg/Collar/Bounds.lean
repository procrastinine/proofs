module

public import Mbl.Heisenberg.Collar.Pieces
public import Mbl.Heisenberg.Collar.Schwarz

/-!
# Norms of the three interactions along the physical line

After using the complex bond variables to estimate the differences,
we set every bond coefficient to one. Only the field displacement
varies on the resulting disc.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

open Metric

variable {c : Cut} {p : Base} {u : ℝ} {z : ℂ}

lemma disc_norm (hz : z ∈ ball (0:ℂ) (u^128)⁻¹) : ‖z‖ ≤ u^(-128:ℤ) := by
  rw [mem_ball,dist_zero_right] at hz
  rw [_root_.zpow_neg,zpow_ofNat]
  exact hz.le

lemma Regular.physical_diff {Λ : Finset ℤ} {F : Point → Op Λ} {d : ℤ}
    (h : Regular u F d) (hu : Large u) :
    DifferentiableOn ℂ (fun z => F (physical z)) (ball 0 (u^128)⁻¹) :=
  h.diff (f := physical) ⟨isOpen_ball,fun _ hz => hu.physical_allowed (disc_norm hz),
    differentiableOn_id,fun _ => differentiableOn_const _⟩

namespace Valid

variable (h : Valid p c.sites)
include h

lemma west_regular : Regular p.u (westPiece c p) 9 :=
  ((h.subset c.westSites_sub).regular_correction.lift c.westSites_west).add
    ((h.subset (c.leftWing_sub.trans c.westSites_sub)).regular_boundary c.left_west c.a)
    h.toLarge (by decide) (by decide)

lemma east_regular : Regular p.u (eastPiece c p) 10 :=
  (((h.subset c.eastSites_sub).regular_correction.lift c.eastSites_east).sub
    ((h.subset c.mid_sub).regular_correction.lift c.mid_east)
    h.toLarge (by decide : (8:ℤ) < 9) (by decide)).add
    ((h.subset (c.rightWing_sub.trans c.eastSites_sub)).regular_boundary c.right_east c.lastSite)
    h.toLarge (by decide) (by decide)

lemma cross_regular : Regular p.u (cross c p) 10 :=
  ((h.regular_correction.lift c.sites_sub).sub
    ((h.subset c.westSites_sub).regular_correction.lift c.west_strip)
    h.toLarge (by decide : (8:ℤ) < 9) (by decide)).sub
    (((h.subset c.eastSites_sub).regular_correction.lift c.east_strip).sub
      ((h.subset c.mid_sub).regular_correction.lift c.mid_strip)
      h.toLarge (by decide : (8:ℤ) < 9) (by decide))
    h.toLarge (by decide) (by decide)

lemma left_regular : Regular p.u (fromLeft c p) 9 :=
  (h.regular_boundary c.sites_sub c.a).sub
    ((h.subset (c.leftWing_sub.trans c.westSites_sub)).regular_boundary c.left_strip c.a)
    h.toLarge (by decide) (by decide)

lemma right_regular : Regular p.u (fromRight c p) 9 :=
  (h.regular_boundary c.sites_sub c.lastSite).sub
    ((h.subset (c.rightWing_sub.trans c.eastSites_sub)).regular_boundary c.right_strip c.lastSite)
    h.toLarge (by decide) (by decide)

lemma remainder_regular : Regular p.u (remainder c p) 12 :=
  (h.cross_regular.add h.left_regular h.toLarge (by decide : (10:ℤ) < 11) (by decide)).add
    h.right_regular h.toLarge (by decide) (by decide)

lemma west_bound (hz : ‖z‖ ≤ p.u^(-128:ℤ)) : ‖westPiece c p (physical z)‖ ≤ (p.u^1000)⁻¹ :=
  h.west_regular.first_order h.toLarge (by decide) (fun _ => h.west_zero) hz

lemma east_bound (hz : ‖z‖ ≤ p.u^(-128:ℤ)) : ‖eastPiece c p (physical z)‖ ≤ (p.u^1000)⁻¹ :=
  h.east_regular.first_order h.toLarge (by decide) (fun _ => h.east_zero) hz

lemma remainder_bound (hm : 1 ≤ c.m) (hz : ‖z‖ ≤ p.u^(-128:ℤ)) :
    ‖remainder c p (physical z)‖ ≤ (p.u^(1000*c.m))⁻¹ := by
  have he := h.cross_regular.high_order h.toLarge (by decide)
    c.mid (by rwa [c.mid_size]) h.cross_zero hz
  have hl := h.left_regular.high_order h.toLarge (by decide)
    c.leftWing (by rwa [c.left_size]) h.left_zero hz
  have hr := h.right_regular.high_order h.toLarge (by decide)
    c.rightBonds (by rwa [c.right_size]) h.right_zero hz
  rw [c.mid_size] at he
  rw [c.left_size] at hl
  rw [c.right_size] at hr
  have hs := (norm_add_le _ _).trans (h.toLarge.plus he hl
    (by omega : -1000*(c.m:ℤ)-4 < -1000*c.m-3) (by omega))
  rw [remainder,← zpow_natCast,← _root_.zpow_neg]
  push_cast
  exact (norm_add_le _ _).trans (h.toLarge.plus hs hr (by omega) (by omega))

end Valid

end Mbl.Heisenberg.Collar
