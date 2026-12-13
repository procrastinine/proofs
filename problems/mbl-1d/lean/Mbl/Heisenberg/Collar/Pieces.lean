module

public import Mbl.Heisenberg.Collar.Geometry
public import Mbl.Heisenberg.Collar.Factor

/-!
# The retained terms and the remainder

The two overlapping intervals share the middle third. To count its
energy only once we subtract that correction on the eastern side.
Three differences remain, one from the overlapping energies and one
from each exterior exchange. Each vanishes on deleting any one of the
bonds in its own third of the cut.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Collar

open Matrix Finset Mbl.Memory Spectral Rotation Rotation.CoreProblem
open scoped Matrix.Norms.L2Operator

variable {c : Cut} {p : Base} {x : Point}

def westPiece (c : Cut) (p : Base) (x : Point) : Op c.west :=
  embed c.westSites_west (p.correction c.westSites x) + p.boundary c.left_west c.a x

def eastPiece (c : Cut) (p : Base) (x : Point) : Op c.east :=
  (embed c.eastSites_east (p.correction c.eastSites x) -
    embed c.mid_east (p.correction c.mid x)) + p.boundary c.right_east c.lastSite x

def cross (c : Cut) (p : Base) (x : Point) : Op c.strip :=
  (embed c.sites_sub (p.correction c.sites x) - embed c.west_strip (p.correction c.westSites x)) -
  (embed c.east_strip (p.correction c.eastSites x) - embed c.mid_strip (p.correction c.mid x))

def fromLeft (c : Cut) (p : Base) (x : Point) : Op c.strip :=
  p.boundary c.sites_sub c.a x - p.boundary c.left_strip c.a x

def fromRight (c : Cut) (p : Base) (x : Point) : Op c.strip :=
  p.boundary c.sites_sub c.lastSite x - p.boundary c.right_strip c.lastSite x

def remainder (c : Cut) (p : Base) (x : Point) : Op c.strip :=
  (cross c p x + fromLeft c p x) + fromRight c p x

lemma recombine (hm : 1 ≤ c.m) (p : Base) (x : Point) :
    embed c.west_sub (westPiece c p x) + embed c.east_sub (eastPiece c p x) + remainder c p x =
    embed c.sites_sub (p.correction c.sites x) + p.boundary c.sites_sub c.a x +
      p.boundary c.sites_sub c.lastSite x := by
  obtain ⟨ha,ha'⟩ := c.left_contact hm
  obtain ⟨hb,hb'⟩ := c.right_contact hm
  rw [westPiece,eastPiece,remainder,cross,fromLeft,fromRight,map_add,map_add,map_sub,
    embed_trans,embed_trans,embed_trans,p.boundary_embed _ _ ha ha',p.boundary_embed _ _ hb hb']
  abel

namespace Valid

variable (h : Valid p c.sites)
include h

lemma west_zero (hx : Allowed p.u x) (hz : ∀ i, x.bond i = 0) : westPiece c p x = 0 := by
  rw [westPiece,(h.subset c.westSites_sub).correction_zero hx hz,p.boundary_zero _ _ (hz _),
    map_zero,add_zero]

lemma east_zero (hx : Allowed p.u x) (hz : ∀ i, x.bond i = 0) : eastPiece c p x = 0 := by
  rw [eastPiece,(h.subset c.eastSites_sub).correction_zero hx hz,
    (h.subset c.mid_sub).correction_zero hx hz,p.boundary_zero _ _ (hz _),
    map_zero,map_zero,sub_zero,add_zero]

lemma cross_zero (i : ℤ) (hi : i ∈ c.mid) (x : Point) (hx : Allowed p.u x)
    (hr : RealPoint x) (hz : x.bond i = 0) : cross c p x = 0 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have ha : c.a ≤ i := by omega
  have hb : i ≤ c.lastSite := by unfold Cut.lastSite; omega
  have s : Split c.sites (Ioc c.a i) (Ioc i c.lastSite) i := split_interval ha hb
  have w : Split c.westSites (Ioc c.a i) (Ioc i (c.a+2*c.m)) i := split_interval ha hu
  have e : Split c.eastSites (Ioc (c.a+c.m) i) (Ioc i c.lastSite) i := split_interval hl.le hb
  have m : Split c.mid (Ioc (c.a+c.m) i) (Ioc i (c.a+2*c.m)) i := split_interval hl.le hu
  rw [cross,s.correction_embed h hx hr hz c.sites_sub,
    w.correction_embed (h.subset c.westSites_sub) hx hr hz c.west_strip,
    e.correction_embed (h.subset c.eastSites_sub) hx hr hz c.east_strip,
    m.correction_embed (h.subset c.mid_sub) hx hr hz c.mid_strip]
  abel

lemma left_zero (i : ℤ) (hi : i ∈ c.leftWing) (x : Point) (hx : Allowed p.u x)
    (hr : RealPoint x) (hz : x.bond i = 0) : fromLeft c p x = 0 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  have hb : i ≤ c.lastSite := by unfold Cut.lastSite; omega
  have hd (b : ℤ) : Disjoint (Ioc i b) {c.a,c.a+1} := by
    rw [disjoint_left]
    simp only [mem_Ioc,mem_insert,mem_singleton]
    omega
  exact sub_eq_zero.mpr
    (((split_interval hl.le hb).boundary_left h hx hr hz c.sites_sub (hd _)).trans
      ((split_interval hl.le hu).boundary_left
        (h.subset (c.leftWing_sub.trans c.westSites_sub)) hx hr hz c.left_strip (hd _)).symm)

lemma right_zero (i : ℤ) (hi : i ∈ c.rightBonds) (x : Point) (hx : Allowed p.u x)
    (hr : RealPoint x) (hz : x.bond i = 0) : fromRight c p x = 0 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have ha : c.a ≤ i := by omega
  have hd (a : ℤ) : Disjoint (Ioc a i) {c.lastSite,c.lastSite+1} := by
    rw [disjoint_left]
    simp only [mem_Ioc,mem_insert,mem_singleton]
    omega
  exact sub_eq_zero.mpr
    (((split_interval ha hu.le).boundary_right h hx hr hz c.sites_sub (hd _)).trans
      ((split_interval hl hu.le).boundary_right
        (h.subset (c.rightWing_sub.trans c.eastSites_sub)) hx hr hz c.right_strip (hd _)).symm)

end Valid

end Mbl.Heisenberg.Collar
