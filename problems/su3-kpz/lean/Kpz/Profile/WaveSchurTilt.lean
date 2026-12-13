module

public import Kpz.Profile.WaveSchurTiltLimit
public import Kpz.Profile.WavePainleveTilt

/-!
# The normalized pair at all nonnegative offsets from a single mesh
-/

@[expose] public section

noncomputable section

open Real Filter Set
open scoped Topology

namespace Kpz.Profile.Schur

def Zoom.tilt {ι : Type*} (A : Zoom ι) : Painleve.Tilt where
  q := A.Q
  v := A.D
  X := A.X
  Y := A.Y
  scalar := A.solution
  pair := A.lax
  continuous_X := A.continuous_X
  continuous_Y := A.continuous_Y
  first := A.tilt_X
  second := A.tilt_Y
  primitive := A.primitive

namespace Rectangle

theorem tilt_exists : Nonempty Painleve.Tilt :=
  ⟨(zoom (x:=0) (by norm_num) (Ultrafilter.of toward) (Ultrafilter.of_le toward)).tilt⟩

end Rectangle

end Kpz.Profile.Schur
