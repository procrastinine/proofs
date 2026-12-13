module

public import Mbl.Heisenberg.Locality.Support
public import Mbl.Localization.Heavy.LocalRotation

/-!
# Functional calculus on a finite support

The support of a power series in one observable is contained in the
support of that observable. The result applies to real and imaginary
times.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator
open Filter Mbl.Localization.Heavy
open scoped Topology

namespace Supported

variable {Λ S : Finset ℤ} {X Y : Op Λ}

theorem pow (h : Supported S X) (n : ℕ) : Supported S (X^n) :=
  supported_pow h n

theorem limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → Op Λ}
    (ht : Tendsto f l (𝓝 X)) (hs : ∀ i, Supported S (f i)) : Supported S X :=
  supported_limit ht hs

theorem exp (h : Supported S X) : Supported S (NormedSpace.exp X) :=
  supported_exp h

theorem propagator (h : Supported S X) (t : ℝ) : Supported S (Memory.propagator X t) := by
  rw [Memory.propagator, ← Complex.coe_smul]
  exact ((h.smul _).smul _).exp

theorem orbit (hx : Supported S X) (hy : Supported S Y) (t : ℝ) :
    Supported S (Memory.orbit X Y t) :=
  ((hx.propagator t).mul hy).mul (hx.propagator t).star

end Supported

end Mbl.Heisenberg
