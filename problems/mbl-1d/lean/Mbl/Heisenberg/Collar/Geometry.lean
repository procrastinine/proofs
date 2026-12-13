module

public import Mbl.Heisenberg.Collar.Split

/-!
# The intervals on the two sides of the cut

Each side keeps the middle spins, so its diagonal energy may depend on
them. Only the outer third is used to rotate the exterior exchange.
For each of the three discarded differences there are m bonds whose
individual deletion makes that difference vanish.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Matrix Finset Mbl.Memory Collar Rotation
open scoped Matrix.Norms.L2Operator

lemma Collar.split_interval {a b i : ℤ} (ha : a ≤ i) (hb : i ≤ b) :
    Split (Ioc a b) (Ioc a i) (Ioc i b) i := by
  refine ⟨?_,?_,?_,fun j hj => (mem_Ioc.mp hj).2,fun j hj => (mem_Ioc.mp hj).1⟩
  · exact fun j hj => mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans hb⟩
  · exact fun j hj => mem_Ioc.mpr
      ⟨ha.trans_lt (mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2⟩
  · ext j
    simp only [mem_union,mem_Ioc]
    omega

namespace Rotation.Cut

variable (c : Cut)

def lastSite : ℤ := c.a+3*c.m
def leftWing := Ioc c.a (c.a+c.m)
def rightWing := Ioc (c.a+2*c.m) c.lastSite
def westSites := Ioc c.a (c.a+2*c.m)
def eastSites := Ioc (c.a+c.m) c.lastSite
def rightBonds := Ico (c.a+2*c.m) c.lastSite

lemma sites_size : c.sites.card = 3*c.m := by
  rw [sites,Int.card_Ioc]
  omega

lemma mid_size : c.mid.card = c.m := by
  rw [mid,Int.card_Ioc]
  omega

lemma left_size : c.leftWing.card = c.m := by
  rw [leftWing,Int.card_Ioc]
  omega

lemma right_size : c.rightBonds.card = c.m := by
  rw [rightBonds,lastSite,Int.card_Ico]
  omega

lemma westSites_sub : c.westSites ⊆ c.sites := by
  intro i hi
  simp only [westSites,sites,mem_Ioc] at hi ⊢
  omega

lemma eastSites_sub : c.eastSites ⊆ c.sites := by
  intro i hi
  simp only [eastSites,sites,lastSite,mem_Ioc] at hi ⊢
  omega

lemma westSites_west : c.westSites ⊆ c.west := by
  intro i hi
  simp only [westSites,west,mem_Ioc,mem_Icc] at hi ⊢
  omega

lemma eastSites_east : c.eastSites ⊆ c.east := by
  intro i hi
  simp only [eastSites,east,lastSite,mem_Ioc,mem_Icc] at hi ⊢
  omega

lemma leftWing_sub : c.leftWing ⊆ c.westSites := by
  intro i hi
  simp only [leftWing,westSites,mem_Ioc] at hi ⊢
  omega

lemma rightWing_sub : c.rightWing ⊆ c.eastSites := by
  intro i hi
  simp only [rightWing,eastSites,mem_Ioc] at hi ⊢
  omega

lemma mid_eastSites : c.mid ⊆ c.eastSites := by
  intro i hi
  simp only [mid,eastSites,lastSite,mem_Ioc] at hi ⊢
  omega

lemma mid_sub : c.mid ⊆ c.sites := c.mid_eastSites.trans c.eastSites_sub

lemma left_west : c.leftWing ⊆ c.west := c.leftWing_sub.trans c.westSites_west
lemma right_east : c.rightWing ⊆ c.east := c.rightWing_sub.trans c.eastSites_east
lemma mid_east : c.mid ⊆ c.east := c.mid_eastSites.trans c.eastSites_east

lemma left_strip : c.leftWing ⊆ c.strip := c.left_west.trans c.west_sub
lemma right_strip : c.rightWing ⊆ c.strip := c.right_east.trans c.east_sub
lemma west_strip : c.westSites ⊆ c.strip := c.westSites_west.trans c.west_sub
lemma east_strip : c.eastSites ⊆ c.strip := c.eastSites_east.trans c.east_sub
lemma mid_strip : c.mid ⊆ c.strip := c.mid_east.trans c.east_sub

lemma left_contact (hm : 1 ≤ c.m) : c.a ∈ c.west ∧ c.a+1 ∈ c.west := by
  simp only [west,mem_Icc]
  omega

lemma right_contact (hm : 1 ≤ c.m) : c.lastSite ∈ c.east ∧ c.lastSite+1 ∈ c.east := by
  simp only [east,lastSite,mem_Icc]
  omega

end Rotation.Cut

end Mbl.Heisenberg
