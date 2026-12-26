import Kpz.WeakField.RingBounds

/-!
# Two lower bounds on the second moment

The centered successor current gives a term proportional to the square
of the field. Multiplying it by the centered spin supplies a second
term inversely proportional to the ring length. Both estimates use
the same comparison with the infinite-chain current.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.Yangian.Periodic Kpz.Setting
open Kpz.Yangian hiding centered
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.WeakField

variable {d m n : ℕ} [NeZero d] [NeZero m] [NeZero n] {K : ℝ}

namespace Experiment

variable (R : Experiment d) {s t : ℝ}

open Kpz.ThermalTransport Kpz.ThermalTransport.Weighted Kpz.Singlet
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {E : Equilibrium F} (A : Charge E)

theorem two_tests (m : ℕ) [NeZero m] (hn : 4 ≤ n)
    {a B ε : ℝ} (ha : 0 ≤ a) (hB : 0 < B) (hb : R.Variances m hn s B)
    (hx : a * |s| ≤ |R.overlap m n s|) (hd : a ≤ -deriv (R.overlap m n) s)
    (ht : 0 ≤ t) (hcomp : ∀ u ∈ Set.Icc 0 t, R.current m hn s u ≤
      (E.phi A.j A.j 0 u).re + ε) :
    ((a*|s|)^2/B - ε) * t^2 ≤ A.correlation.moment 2 t * A.correlation.χ ∧
    (a^2/(24 * Real.exp B * (m*n:ℕ)) - ε) * t^2 ≤
      A.correlation.moment 2 t * A.correlation.χ := by
  let H := hamiltonian hn R.h
  let Q := hamiltonian hn R.q
  let X := hamiltonian hn R.x
  let J := hamiltonian hn R.j
  let T := tilt H R.β Q s
  have hH : Hᴴ = H := hamiltonian_star hn R.energy
  have hq : Qᴴ = Q := hamiltonian_star hn R.spin
  have hx' : Xᴴ = X := hamiltonian_star hn R.test
  have hj : Jᴴ = J := hamiltonian_star hn R.flux
  have hT : Tᴴ = T := tilt_herm hH hq R.β s
  have hc : Commute T H := ((Commute.refl H).smul_left R.β).add_left
    ((R.conserved hn).symm.smul_left s)
  have hc' : Commute T Q := ((R.conserved hn).smul_left R.β).add_left
    ((Commute.refl Q).smul_left s)
  have hL : 1 ≤ ((m*n:ℕ):ℝ) := by exact_mod_cast NeZero.pos (m*n)
  have hLp := zero_lt_one.trans_le hL
  constructor
  · refine project A hT hH hj (herm_center hT hx') hc (comm_center T (R.invariant hn))
      hLp ?_ (by positivity) hB (test_norm hT hx' hLp hb.2) ht hcomp
    rw [center_pair hT]
    rw [R.overlap_eq hn,signal] at hx
    exact hx
  · have hcom : Commute (centered T 1 Q) (centered T 1 X) :=
      comm_center T (comm_center T (R.compat hn).symm).symm
    refine project A hT hH hj (product_hermitian (herm_center hT hq) (herm_center hT hx') hcom)
      hc ((comm_center T (R.conserved hn)).mul_right (comm_center T (R.invariant hn)))
      hLp ?_ ha (by positivity)
      (product_norm hT hq hx' hc' (R.commute hn s) (R.compat hn) hL hb.1 hb.2) ht hcomp
    rw [(R.slope hn m s).deriv,neg_div,neg_neg] at hd
    exact hd.trans (le_abs_self _)

end Experiment

end Kpz.WeakField
