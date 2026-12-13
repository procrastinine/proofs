module

public import Kpz.Profile.WavePainleveRanges

/-!
# Checking consecutive pieces on a half-integer grid

The data at a shared endpoint are stored only once. The final endpoint is
the zero jet. Its exact vanishing allows a one-sided comparison at the
right end of the interval.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

def joint : List Seed → Jet
  | [] => ⟨0,0,0⟩
  | u :: _ => u.left

def check (c : ℤ) : List Seed → Bool
  | [] => true
  | u :: us =>
    checkEquation c u (joint us) && checkRanges c (u.coefficients c (joint us)) &&
    check (c+2) us

end Kpz.Profile.Painleve
