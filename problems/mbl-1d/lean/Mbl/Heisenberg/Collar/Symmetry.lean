module

public import Mbl.Heisenberg.Collar.Pieces
public import Mbl.Heisenberg.Collar.Anchor
public import Mbl.Heisenberg.Collar.Charge

/-!
# Physical symmetries and dependence on the fields

All three terms conserve the spin count on their own support. The
retained corrections are diagonal and the shortened boundary rotations
are disjoint from the middle third, so each middle spin commutes with
both retained terms.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {c : Cut} {p q : Base} {x : Point} {t : ℝ}

namespace Valid

variable (h : Valid p c.sites) (hx : Allowed p.u x) (hr : RealPoint x)
include h hx hr

lemma west_observable : Observable (westPiece c p x) :=
  (((h.subset c.westSites_sub).correction_observable hx hr).lift c.westSites_west).add
    ((h.subset (c.leftWing_sub.trans c.westSites_sub)).boundary_observable hx hr _ _)

lemma east_observable : Observable (eastPiece c p x) :=
  ((((h.subset c.eastSites_sub).correction_observable hx hr).lift c.eastSites_east).sub
    (((h.subset c.mid_sub).correction_observable hx hr).lift c.mid_east)).add
    ((h.subset (c.rightWing_sub.trans c.eastSites_sub)).boundary_observable hx hr _ _)

lemma remainder_observable : Observable (remainder c p x) := by
  have hw := h.subset c.westSites_sub
  have he := h.subset c.eastSites_sub
  have hm := h.subset c.mid_sub
  have hc : Observable (cross c p x) :=
    (((h.correction_observable hx hr).lift c.sites_sub).sub
      ((hw.correction_observable hx hr).lift c.west_strip)).sub
      (((he.correction_observable hx hr).lift c.east_strip).sub
        ((hm.correction_observable hx hr).lift c.mid_strip))
  have hl : Observable (fromLeft c p x) :=
    (h.boundary_observable hx hr c.sites_sub c.a).sub
      ((hw.subset c.leftWing_sub).boundary_observable hx hr c.left_strip c.a)
  have hr' : Observable (fromRight c p x) :=
    (h.boundary_observable hx hr c.sites_sub c.lastSite).sub
      ((he.subset c.rightWing_sub).boundary_observable hx hr c.right_strip c.lastSite)
  exact (hc.add hl).add hr'

lemma west_control {i : ℤ} (hi : i ∈ c.mid) :
    Commute (westPiece c p x) (Z c.west i) := by
  refine ((h.subset c.westSites_sub).correction_control hx hr _ _).add_left
    (p.boundary_control x _ ?_ ?_) <;>
    simp only [Cut.mid,Cut.leftWing,mem_Ioc,mem_insert,mem_singleton] at hi ⊢ <;> omega

lemma east_control {i : ℤ} (hi : i ∈ c.mid) :
    Commute (eastPiece c p x) (Z c.east i) := by
  refine (((h.subset c.eastSites_sub).correction_control hx hr _ _).sub_left
    ((h.subset c.mid_sub).correction_control hx hr _ _)).add_left
    (p.boundary_control x _ ?_ ?_) <;>
    simp only [Cut.mid,Cut.rightWing,Cut.lastSite,mem_Ioc,mem_insert,mem_singleton] at hi ⊢ <;> omega

end Valid

lemma Coincide.west (h : Coincide p q t c.westSites) :
    westPiece c p (physical t) = westPiece c q (physical 0) := by
  rw [westPiece,westPiece,h.correction,(h.subset c.leftWing_sub).boundary]

lemma Coincide.east (h : Coincide p q t c.eastSites) :
    eastPiece c p (physical t) = eastPiece c q (physical 0) := by
  rw [eastPiece,eastPiece,h.correction,(h.subset c.mid_eastSites).correction,
    (h.subset c.rightWing_sub).boundary]

lemma Coincide.remainder_eq (h : Coincide p q t c.sites) :
    remainder c p (physical t) = remainder c q (physical 0) := by
  have hw := h.subset c.westSites_sub
  have he := h.subset c.eastSites_sub
  rw [remainder,remainder,cross,cross,fromLeft,fromLeft,fromRight,fromRight,
    h.correction,hw.correction,he.correction,(h.subset c.mid_sub).correction,
    h.boundary,h.boundary,(hw.subset c.leftWing_sub).boundary,(he.subset c.rightWing_sub).boundary]

end Mbl.Heisenberg.Collar
