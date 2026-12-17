import Kpz.ThermalState.FusionSpectralAtoms

/-!
# The source determined by top-normalized spectral phases
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def tableMeans (T : AtomTable) : Means := fun a s z => read z (T a s)

structure SpectralTable (T : AtomTable) : Prop where
  supports : ∀ a s, Supported (T a s) 2
  real : ∀ a s k, (T a s k).im = 0

lemma read_regular {X : Atoms} (hs : Supported X 2) (hr : ∀ k, (X k).im = 0) :
    StripReal (fun z => read z X) := by
  simp only [read_apply]
  apply StripReal.sum
  intro k hk
  have he : 2 ≤ k := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hk (hs k h)
  have hp : 1/2 < (k:ℝ)/2 := by linarith [show (2:ℝ) ≤ k by exact_mod_cast he]
  have ht := (pair_regular hp).smul (X k).re
  have hm : ((X k).re:ℂ) = X k := by apply Complex.ext <;> simp [hr]
  rw [hm] at ht
  exact ht

variable {T : AtomTable} {site : RowIndex d} {N : ℕ → ℂ → ℂ}

lemma SpectralTable.top (h : SpectralTable T) : TopData T (tableMeans T) :=
  ⟨h.supports,fun _ _ _ _ => rfl⟩

lemma SpectralTable.regular (h : SpectralTable T) (a s : ℕ) : StripReal (tableMeans T a s) :=
  read_regular (h.supports _ _) (h.real _ _)

def siteLayers (site : RowIndex d) (T : AtomTable) : Layers d :=
  withSlots T (site.1.val+1) (site.2+1)

def siteSource (site : RowIndex d) (T : AtomTable) (N : ℕ → ℂ → ℂ) :=
  fromMeans d (shifted site (tableMeans T) N)

lemma siteSource_eq (site : RowIndex d) (T : AtomTable) (N : ℕ → ℂ → ℂ)
    (a : Jet.Plane d) (n : ℕ) :
    siteSource site T N (a,n) = view (siteLayers site T) a n := by
  funext z
  rw [siteSource,shifted_eq,view,siteLayers,withSlots,map_add]
  congr 1
  · simp only [boundaryDifferenceA,map_add,map_sub,fromMeans,boundaryDifference,tableMeans]
  · simp only [contribution,Nat.add_right_cancel_iff]
    split <;> simp [read_atom,radius_eq]

structure SourceModel (site : RowIndex d) (T : AtomTable) (N : ℕ → ℂ → ℂ)
    : Prop extends SpectralTable T where
  fusion : TraceRelation d (shifted site (tableMeans T) N)

namespace SourceModel

variable (h : SourceModel site T N)
include h

lemma data : LaplaceData (siteLayers site T) (shifted site (tableMeans T) N)
    (site.1.val+1) (site.2+1) := h.top.discrete site N

lemma regular (i : RowIndex d) (hi : i ≠ site) : StripReal (siteSource site T N i) :=
  shifted_regular h.toSpectralTable.regular site N i hi

lemma pole : ∃ G, Pole (siteSource site T N site) 0 G :=
  shifted_pole h.toSpectralTable.regular site N

lemma decay (a : Jet.Plane d) (j : ℕ) :
    TailBound (4+j) (fun n => iteratedDeriv j (siteSource site T N (a,n))) := by
  simp only [siteSource_eq]
  have hs := site.1.isLt
  exact h.data.decay h.fusion (by omega) (by omega) _ _

open ThermalHierarchy in
lemma small (c : Flows) : Small (source (siteSource site T N) c) :=
  small_source h.decay c

lemma box (ha : site.1.val = 0) (hs : site.2 = 0) (a : Jet.Plane d) (n : ℕ) :
    siteSource site T N (a,n) = fundamental a n := by
  have hd := h.data
  rw [ha,hs] at hd
  rw [siteSource_eq,hd.box h.fusion]

lemma asymptotic (j : ℕ) (a : Jet.Plane d) :
    TailBound (5+j) (fun n => iteratedDeriv j (fun z => siteSource site T N (a,n) z -
      ratio d (site.1.val+1) (site.2+1) * fundamental a n z)) := by
  simp only [siteSource_eq]
  have hs := site.1.isLt
  exact h.data.estimate h.fusion (by omega) (by omega) j a

end SourceModel

end Kpz.ThermalState.Fusion
