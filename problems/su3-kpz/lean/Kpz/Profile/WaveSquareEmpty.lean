import Kpz.Profile.WaveSquarePhysical

/-!
# The square of side zero

With zero length the moment formula for every incoming edge reduces
to an identity matrix in the tensor representation. Uniqueness then
identifies the full law as the point mass on the four identity loops.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
open scoped ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk

variable (n : ℕ)

def empty : Table n := fun i => ContinuousMap.const _ ((1 : SquareMatrix n) i.2.2.1 i.2.2.2)

lemma empty_read (e o : Bool) (z : ℂ) : (empty n).read e o z = 1 := by
  ext i j : 1
  rfl

lemma empty_factored : (empty n).Factorization := by
  refine ⟨fun _ => differentiable_const _,fun e o => empty_read n e o _,?_,?_,?_⟩
  · intro e o z
    simp [empty_read]
  · intro e o z
    simp [empty_read]
  intro w _
  simp [Table.Balanced,Table.P,Table.Q,Table.R,Table.S,empty_read]

variable [NeZero n]

lemma empty_moment (e : Bool) (k : ℕ) (s : Fin k → Bool) (i : Fin k → Channel n) :
    monomial s i ((empty n).grid e) = target n 0 s i := by
  simp only [target,Word.limiting,mul_zero,zero_smul,NormedSpace.exp_zero]
  rw [← tpv_one]
  change (∏ l, Word.signed (s l) (((empty n).grid e (i l)):ℂ)) = ∏ l,
    (1 : SquareMatrix n) (i l).2.1 (i l).2.2
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [(empty_factored n).grid_eq e (i l).1 (i l).2.1 (i l).2.2,empty_read]
  exact congrArg (fun M => M (i l).2.1 (i l).2.2) (Word.promote_one (n := n) (s l))

lemma initial_distribution :
    (law n 0 : Measure (Table n)) = Measure.dirac (empty n) := by
  let ν : ProbabilityMeasure (Table n) := ⟨Measure.dirac (empty n),inferInstance⟩
  suffices h : SquareLaw (fun _ => 0) ν by
    exact congrArg ProbabilityMeasure.toMeasure ((square n le_rfl).unique h)
  constructor
  · change ∀ᵐ A ∂Measure.dirac (empty n), A.Factorization
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr (empty_factored n)
  · apply (indepFun_const_left (μ := Measure.dirac (empty n))
      (Table.edge false false (empty n)) (Table.edge true false)).congr _ Filter.EventuallyEq.rfl
    rw [ae_dirac_eq]
    exact Filter.eventually_pure.mpr rfl
  intro e k s i
  exact (integral_dirac _ _).trans (empty_moment n e k s i)

lemma initial_kernel (p : ℂ × ℂ) : kernel n 0 p = 1 := by
  rw [kernel,kernelMean,initial_distribution,integral_dirac]
  simp [Table.loop,Table.ratio,Table.R,Table.P,empty_read,normalized,NeZero.ne n]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
