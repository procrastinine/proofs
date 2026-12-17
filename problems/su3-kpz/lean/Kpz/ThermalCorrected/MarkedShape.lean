import Kpz.ThermalCorrected.MarkedMoments
import Kpz.ThermalCorrected.ClusterError

/-!
# The widths seen by a marked sweep

We use a single cell of the length of the core to compute the memory
of the sweep. The physical state and the probability of the core
always refer to the four actual cells.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

variable {L : Law}

def Cluster.Rates.half (R : Cluster.Rates L m) : Cluster.Rates L m where
  q := R.q
  c := R.c/2
  pos := R.pos
  small := R.small
  tilt := half_pos R.tilt
  moment k := by
    refine (R.moment k).of_nonneg_of_le ?_ ?_
    · intro x
      have := Cluster.nonnegative L x
      have := R.pos
      positivity
    · intro x
      have := Cluster.nonnegative L x
      have := R.pos
      gcongr
      exact half_le_self R.tilt.le

namespace Margin

variable (R : Cluster.Rates L m)

def coreCell (x : Core m) : Cell m := ([],Core.size x-(m+1))

lemma core_size (x : Core m) : Cell.size (coreCell x) = Core.size x := by
  have := Core.lower x
  simp [Cell.size_eq,coreCell,duration]
  omega

def shape (x : Margin m) : Cluster m :=
  let xs := x.2.1 ++ coreCell x.1 :: x.2.2
  (xs.headD (coreCell x.1),xs.tail)

lemma shape_cells (x : Margin m) :
    Cluster.chain (shape x) = x.2.1 ++ coreCell x.1 :: x.2.2 := by
  unfold Cluster.chain shape
  cases x.2.1 <;> rfl

lemma shape_widths (x : Margin m) : (Cluster.chain (shape x)).map Cell.size = widths x := by
  rw [shape_cells,List.map_append,List.map_cons,core_size]
  rfl

lemma shape_size (x : Margin m) : Cluster.size (shape x) = size x := by
  rw [Cluster.size,duration,shape_widths,width_sum]

lemma shape_links (x : Margin m) : Cluster.links (shape x) = links x := by
  have h := length x
  rw [← shape_widths,List.length_map,Cluster.chain,List.length_cons] at h
  exact Nat.add_right_cancel h

lemma shape_prefix (x : Margin m) :
    Cell.size (shape x).1 + ((shape x).2.map Cell.size).sum = size x := shape_size x

def envelope (x : Margin m) := Cluster.envelope R.half (shape x)

lemma envelope_eq (x : Margin m) :
    envelope R x = R.q^links x * Real.exp (R.c/2*size x) * (size x:ℝ)^2 := by
  rw [envelope,Cluster.envelope,shape_links,shape_size]
  rfl

lemma envelope_pos (x : Margin m) : 0 < envelope R x :=
  Cluster.envelope_pos R.half (shape x)

lemma envelope_lower (x : Margin m) : R.q^links x ≤ envelope R x := by
  rw [← shape_links]
  exact Cluster.envelope_lower R.half (shape x)

theorem moments (k : ℕ) : Summable
    (fun x : Margin m => mass L x * envelope R x * (size x:ℝ)^k) := by
  refine (R.marked (2+k)).congr fun x => ?_
  rw [envelope_eq,pow_add]
  ring

end Margin

end Kpz.ThermalTransport.FiniteRow.Renewal

