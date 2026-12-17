import Kpz.ThermalDefect.StackResponse

/-!
# Reconstructing a finite response from derivatives at zero

The representative of a jet is its Taylor polynomial. It is used
only to define a linear map on a finite-dimensional space. Equality
with the original perturbation follows from equality of derivatives.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Fin.NatCast Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}


section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def inputs (m : ℕ) (F : ℝ → E) (i : Fin m) := iteratedDeriv i.val F 0

def polynomial (X : Fin m → E) (t : ℝ) :=
  ∑ j, t^j.val • ((j.val.factorial:ℝ)⁻¹ • X j)

omit [NeZero m] in
lemma polynomial_smooth (X : Fin m → E) : ContDiff ℝ ∞ (polynomial X) := by
  unfold polynomial
  fun_prop

omit [NeZero m] in
lemma polynomial_jet (X : Fin m → E) (k : ℕ) :
    iteratedDeriv k (polynomial X) 0 = if h : k < m then X ⟨k,h⟩ else 0 := by
  have he (j : Fin m) :
      ContDiffAt ℝ k (fun t : ℝ => t^j.val) 0 := by fun_prop
  unfold polynomial
  rw [iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_smul_const (he _), iteratedDeriv_fun_pow_zero]
    by_cases hk : k < m
    · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k,hk⟩ : Fin m)]
      · simp [smul_smul, Nat.factorial_ne_zero]
      · intro j _ hj
        have hn : k ≠ j.val := fun hh => hj (Fin.ext hh.symm)
        simp [hn]
      · simp
    · rw [dite_eq_right hk]
      exact Finset.sum_eq_zero fun j _ => by
        have hn : k ≠ j.val := by omega
        simp [hn]
  · intros; fun_prop

omit [NeZero m] in
lemma restored (X : Fin m → E) : inputs m (polynomial X) = X := by
  funext i
  simp [inputs, polynomial_jet]

omit [NeZero m] in
lemma polynomial_add (X Y : Fin m → E) :
    polynomial (X+Y) = fun t => polynomial X t + polynomial Y t := by
  funext t
  simp [polynomial, smul_add, Finset.sum_add_distrib]

end

omit [NeZero m] [DecidableEq ι] in
lemma polynomial_smul (z : ℂ) (X : Fin m → Mat ι) :
    polynomial (z • X) = fun t => z • polynomial X t := by
  funext t
  simp only [polynomial, Pi.smul_apply, Finset.smul_sum, smul_comm z]

omit [NeZero d] in
lemma endpoint_same {E : ℝ → Term ι d} (Q : RationalSquare V) (hf : Smooth F) (he : Smooth E)
    (h : Same n F E) (m : ℕ) [NeZero m] :
    Same n (Probe.endpoint Q m F) (Probe.endpoint Q m E) := by
  let L := (auxHom (ι × Fin d) (Cfg d m)).toLinearMap.restrictScalars ℝ
  have h1 := h.linear hf he L
  let i := (0:Fin m)
  have hp := smooth_linear ((eB2 ι).toLinearMap.restrictScalars ℝ) (walk_smooth Q i (m-1))
  have h2 := same_Ad hp (smooth_linear L hf) (smooth_linear L he) h1
  let P := eB2 ι (exchangeAt (d:=d) (i + ((m-1:ℕ):Fin m)))
  have hu : Smooth (fun _ => P) := contDiff_const
  have h3 := same_Ad hu (Probe.smooth_moved Q hf i (m-1))
    (Probe.smooth_moved Q he i (m-1)) h2
  exact h3.linear (Probe.smooth_stopped Q hf i _) (Probe.smooth_stopped Q he i _) Probe.extract

omit [NeZero d] in
set_option maxHeartbeats 500000 in
theorem response_inputs (Q : RationalSquare V) (hf : Smooth F) (hc : width c ≤ m) :
    response Q m (polynomial (inputs m F)) c = response Q m F c := by
  have hm := NeZero.pos m
  have hh : Same (m-1) (polynomial (inputs m F)) F := by
    intro k hk
    rw [polynomial_jet, dite_eq_left (show k < m by omega)]
    rfl
  have hs := endpoint_same Q (polynomial_smooth _) hf hh m
  unfold response
  refine congrArg (encodeRegister ι d m) ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn := width_le.mp hc i hi
  unfold coefficient
  rw [hs i (by omega)]

end Kpz.ThermalDefect
