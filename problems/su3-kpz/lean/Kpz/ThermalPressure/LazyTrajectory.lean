import Kpz.ThermalPressure.LazyBounds

/-!
# An arbitrary finite number of compressed averages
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

/-- On a horizon of radius r every step is a finite thermal projection. -/
def iterateCut (T : Train η R) (β : ℝ) (Q : Matrix α α ℂ) (r j : ℕ) : CutSeries α d :=
  (advanceStep T β r)^[j] (Train.register d Q)

lemma iterate_step (T : Train η R) (β : ℝ) (Q : Matrix α α ℂ) (r j : ℕ) :
    iterateCut T β Q r (j+1) = advanceStep T β r (iterateCut T β Q r j) :=
  Function.iterate_succ_apply' _ _ _

variable {Q : Matrix α α ℂ}

lemma initial (B : ℝ) (r : ℕ) (hQ : T.NormBound β (Train.register d Q) M) :
    Bounds T β B r (Train.register d Q) M := by
  refine ⟨fun _ => register_mem _,hQ,fun m _ ε hε => ?_⟩
  filter_upwards with n
  change T.rms β n (rest T β n m (Train.register d Q n)) ≤ _
  rw [rest_eq _ _ _ _ (register_mem _)]
  exact add_nonneg (mul_nonneg (tail_pos _ _ _ _).le hQ.nonneg) hε.le

/-- Iteration needs the estimate for the translation only on the
finite orbit of the register under these conditional projections. -/
theorem iterate_bound (h : T.FixedEnds) (hB : T.B ≤ B)
    (hQ : T.NormBound β (Train.register d Q) M)
    (hD : 0 < D) (hL : 1 ≤ L) (hm : 1 ≤ m) (hsmall : D*tailRate η β B m ≤ 1/8)
    (hc : ∀ i, Bounds T β B r (iterateCut T β Q r i) (decay L^i*M) →
      Coercive T β m (iterateCut T β Q r i) D L) (j : ℕ) :
    Bounds T β B r (iterateCut T β Q r j) (decay L^j*M) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact initial _ _ hQ
  | succ j ih =>
    rw [iterate_step,pow_succ',mul_assoc]
    exact ⟨fun _ => step_mem _ _ _ _ _,ih.mass_advance h hD hL hm hsmall (hc j ih),
      ih.tail_advance h hB (decay_ge hL)⟩

def Orbit (T : Train η R) (β B : ℝ) (Q : Matrix α α ℂ) (m : ℕ) (M D L : ℝ) : Prop :=
  ∀ r i : ℕ, Bounds T β B r (iterateCut T β Q r i) (decay L^i*M) →
    Coercive T β m (iterateCut T β Q r i) D L

/-- Decay data with all constants independent of the finite radius r. -/
structure Estimate (T : Train η R) (β : ℝ) (Q : Matrix α α ℂ) (M L : ℝ) : Prop where
  length : 1 ≤ L
  bounds : ∀ r j : ℕ, LocalCut (iterateCut T β Q r j) ∧
    T.NormBound β (iterateCut T β Q r j) (decay L^j*M)

lemma estimate (h : T.FixedEnds) (hB : T.B ≤ B)
    (hQ : T.NormBound β (Train.register d Q) M)
    (hD : 0 < D) (hL : 1 ≤ L) (hm : 1 ≤ m) (hsmall : D*tailRate η β B m ≤ 1/8)
    (hc : Orbit T β B Q m M D L) : Estimate T β Q M L := by
  refine ⟨hL,fun r j => ?_⟩
  have ht := iterate_bound h hB hQ hD hL hm hsmall (hc r) j
  exact ⟨ht.locality,ht.mass⟩

end HalfLine

end Kpz.ThermalPressure

