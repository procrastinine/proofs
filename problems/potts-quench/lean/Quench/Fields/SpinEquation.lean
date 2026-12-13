module

public import Quench.Fields.CentralCharge

/-!
# The charged four-spin equation

Fix an output exponent x. An array f j gives the coefficient at x-j,
so multiplication by z acts by forward shift. After clearing the common
factor (z(1-z))^d for a descendant at depth d, prepending a mode
gives a finite stencil on these arrays. We factor the order-six
equation on every such array. The extra factor has no indicial roots
in the two allowed progressions, which proves the order-two equation
coefficient by coefficient, without a convergence assumption.
-/

@[expose] public section
noncomputable section
open Finset
namespace Quench.Virasoro.SpinEquation

/-- Prepend mode n to a word of weight d after clearing denominators. -/
def step (n d : ℕ) (x : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  (((n:ℂ)+1)*d - n*(x-j) + (n:ℂ)^2) * f (j+n) +
  ∑ k ∈ range n, (-1:ℂ)^(n-1+k) * ((n+1).choose k : ℂ) *
    (x-j-k-d-((n:ℂ)-1-k)/15) * f (j+k)

/-- The null vector of the magnetic primary in the ordered partition basis. -/
def sixth (x : ℂ) (f : ℕ → ℂ) :=
  (6304/675) * step 6 0 x f 0 +
  (-1792/675) * step 5 1 x (step 1 0 x f) 0 +
  (3056/135) * step 4 2 x (step 2 0 x f) 0 +
  (-344/15) * step 4 2 x (step 1 1 x (step 1 0 x f)) 0 +
  (-16328/2025) * step 3 3 x (step 3 0 x f) 0 +
  (2392/675) * step 3 3 x (step 2 1 x (step 1 0 x f)) 0 +
  (406/45) * step 3 3 x (step 1 2 x (step 1 1 x (step 1 0 x f))) 0 +
  (-2048/375) * step 2 4 x (step 2 2 x (step 2 0 x f)) 0 +
  (3472/225) * step 2 4 x (step 2 2 x (step 1 1 x (step 1 0 x f))) 0 +
  (-154/15) * step 2 4 x (step 1 3 x (step 1 2 x (step 1 1 x (step 1 0 x f)))) 0 +
  step 1 5 x (step 1 4 x (step 1 3 x (step 1 2 x (step 1 1 x (step 1 0 x f))))) 0

/-- Euler operator E = z(1-z)∂. The second-order equation is
E² - ((7-9z)/15) E - 8/225. -/
def second (x : ℂ) (f : ℕ → ℂ) : ℂ :=
  (x+1/15)*(x-8/15) * f 0 + (x-1)*(31/15-2*x) * f 1 +
    (x-2)*(x-8/5) * f 2

def extra (x : ℂ) : ℂ :=
  (15*x - 43)*(15*x - 19)*(15*x - 4)*(15*x + 2)/50625

def fourth (x : ℂ) (r : ℕ → ℂ) : ℂ :=
  extra x * r 0 -
  (15*x - 19)*(2700*x^3 - 17955*x^2 + 34893*x - 17702)/10125 * r 1 +
  (60750*x^4 - 702675*x^3 + 2930220*x^2 - 5194653*x + 3294422)/10125 * r 2 -
  (2700*x^4 - 41085*x^3 + 228984*x^2 - 551923*x + 483420)/675 * r 3 +
  (x-3)*(3*x-16)*(5*x-23)*(15*x-89)/225 * r 4

def rem (x : ℂ) (f : ℕ → ℂ) (j : ℕ) :=
  second (x-j) (fun k => f (j+k))

set_option maxHeartbeats 2500000 in
theorem factor (x : ℂ) (f : ℕ → ℂ) : sixth x f = fourth x (rem x f) := by
  simp only [sixth, step, Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose,
    fourth, rem, second, extra]
  norm_num
  ring

end Quench.Virasoro.SpinEquation
