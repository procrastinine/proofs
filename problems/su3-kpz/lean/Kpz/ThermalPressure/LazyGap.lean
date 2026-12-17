import Kpz.ThermalPressure.LazyRotation

/-!
# From an adjoint register gap to decay of physical binomial averages
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

variable {r m : ℕ} {A Y : Joint α d (edges n+1)}
variable {X Z : Joint α d (edges n+1)} {B : ℝ}

variable {V : CutSeries α d} {M D L q ε : ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg normalizedHS_sq)

open Kpz.Yangian.Mixed Kpz.ThermalCurrent.Reach Block

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

variable {Q : Mat α} {x : G.form.H}

/-- Conditional compression of an average of the identity and one
full-cut translation. -/
def stepLinear (T : Train η R) (β : ℝ) (n r : ℕ) :
    Module.End ℂ (Joint α d (edges n+1)) :=
  (localMap T β n r).comp ((1/2:ℂ) •
    (LinearMap.id + (advanceMap R n).toAlgHom.toLinearMap))

def iterateLinear (T : Train η R) (β : ℝ) (r j n : ℕ) : Module.End ℂ (Mat α) :=
  let w := ThermalState.weight (splitEnergy η n) β
  (contract ((ntr w)⁻¹ • w)).comp
    ((stepLinear T β n r ^ j).comp (auxHom α _).toLinearMap)

lemma iterateLinear_apply (T : Train η R) (β : ℝ) (r j n : ℕ) (Q : Mat α) :
    iterateLinear T β r j n Q = registerMean η β (iterateCut T β Q r j n) := by
  have hs : (stepLinear T β n r ^ j) (Train.register d Q n) = iterateCut T β Q r j n := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,iterate_step]
      rfl
  rw [register_contract,← hs]
  rfl

lemma AdjointGap.orbit (hg : AdjointGap R A U) (h : T.FixedEnds)
    (hc : ConservedRotations η R P A) (hQ : Q ∈ Submodule.span ℂ (Set.range A))
    (β : ℝ) : HasGap T β Q U := by
  intro r j
  filter_upwards with n
  have he (i X) :
      iterateLinear T β r j n (adM (A i) X) = adM (A i) (iterateLinear T β r j n X) := by
    rw [iterateLinear_apply,iterateLinear_apply,iterate_ad h hc hg,register_ad (hc.conserved i)]
  have hh := hg (iterateLinear T β r j n) he Q hQ
  rw [iterateLinear_apply] at hh
  exact hh

/-- A fixed train, uniformly bounded endpoints, and the tracial
one-site estimate on adjoint images suffice. The estimate uses only
the local, left matrix coefficients of the physical cut. -/
theorem AdjointGap.relaxation (hg : AdjointGap R A U) (h : T.FixedEnds)
    (hc : ConservedRotations η R P A) (hQ : Q ∈ Submodule.span ℂ (Set.range A))
    (hw : ∀ w ∈ leftLocal d, Tested T G (Train.register d Q) x w)
    (hB : T.B ≤ B) (hU : 1 ≤ U)
    (hm : 1 ≤ m) (hsmall : loss η β B * U * tailRate η β B m ≤ 1/8) :
    Relaxed G x (splitCost η β B * normalizedHS Q)
      (loss η β B * U * ((m:ℝ)+1)) :=
  relax_of_gap h hB hU hm hsmall (hg.orbit h hc hQ β) hw

end HalfLine

end Kpz.ThermalPressure

