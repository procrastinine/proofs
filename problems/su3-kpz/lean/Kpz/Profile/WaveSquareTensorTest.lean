import Kpz.Profile.WaveSquareEdgeLaw
import Kpz.Profile.WaveSquareDistribution

/-!
# Tensor tests of an input edge

The test is indexed by arbitrary real probes from a countable set,
arbitrary pairs of matrix indices and a choice of conjugation for each
entry. Organizing it as a matrix makes concatenation ordinary matrix
multiplication.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Lax Kpz.CurrentBound NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table

variable {n m : ℕ} {A B : Edge n} {μ ν : Measure (Edge n)}
  {t u : ℝ}

def testBlock (s : Fin m → Bool) (z : Fin m → ℕ) (B : Edge n) : Word.Algebra n m :=
  Matrix.of fun x y => monomial s (fun i => (z i,x i,y i)) (sample B)

lemma testBlock_tensor (s : Fin m → Bool) (z : Fin m → ℕ) (h : Special (value B)) :
    testBlock s z B =
      tpv (fun i => Word.promote (s i) (value B (Disk.probe (z i)))) := by
  ext x y : 1
  simp only [testBlock,monomial,Matrix.of_apply,Table.sample_value h,tpv,Word.promote,Word.signed]

lemma testBlock_mul (s : Fin m → Bool) (z : Fin m → ℕ)
    (ha : Special (value A)) (hb : Special (value B)) :
    testBlock s z (productEdge (A,B)) = testBlock s z A * testBlock s z B := by
  rw [testBlock_tensor s z (show Special (value (productEdge (A,B))) from ha.mul hb),
    testBlock_tensor s z ha,testBlock_tensor s z hb,tpv_mul]
  simp only [productEdge_value,Word.promote_mul]

lemma testBlock_continuous (s : Fin m → Bool) (z : Fin m → ℕ) (x y : Cfg n m) :
    Continuous (fun B => testBlock s z B x y) :=
  (continuous_monomial _ _).comp sample_continuous

lemma testBlock_integrable [IsFiniteMeasure μ] (s : Fin m → Bool) (z : Fin m → ℕ)
    (x y : Cfg n m) : Integrable (fun B => testBlock s z B x y) μ := by
  let f := monomial s (fun i => (z i,x i,y i))
  have hi : Integrable f (μ.map sample) :=
    (continuous_monomial _ _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact hi.comp_measurable sample_continuous.measurable

variable [NeZero n]

def tested (n : ℕ) [NeZero n] (t : ℝ) (s : Fin m → Bool) (z : Fin m → ℕ) :=
  Word.limiting n s (fun i => Complex.I * Disk.probe (z i)) (((n:ℝ)+1)*t)

lemma tested_add (s : Fin m → Bool) (z : Fin m → ℕ) :
    tested n (t+u) s z = tested n t s z * tested n u s z := by
  unfold tested Word.limiting
  rw [mul_add,add_smul]
  apply Matrix.exp_add_of_commute
  rw [Commute,SemiconjBy,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,smul_comm]

structure RowLaw (t : ℝ) (μ : Measure (Edge n)) : Prop where
  special : ∀ᵐ B ∂μ, Special (value B)
  tests : ∀ m : ℕ, ∀ (s : Fin m → Bool) (z : Fin m → ℕ) (x y : Cfg n m),
    (∫ B, testBlock s z B x y ∂μ) = tested n t s z x y

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem RowLaw.unique (h : RowLaw t μ) (k : RowLaw t ν) : μ = ν := by
  refine same_edge_law h.special k.special ?_
  intro m s i
  exact (h.tests m s (fun l => (i l).1) (fun l => (i l).2.1) (fun l => (i l).2.2)).trans
    (k.tests m s (fun l => (i l).1) (fun l => (i l).2.1) (fun l => (i l).2.2)).symm

set_option maxHeartbeats 500000 in
theorem RowLaw.concat (h : RowLaw t μ) (k : RowLaw u ν) :
    RowLaw (t+u) ((μ.prod ν).map productEdge) := by
  have ha : ∀ᵐ p ∂μ.prod ν, Special (value p.1) ∧ Special (value p.2) :=
    (measurePreserving_fst.quasiMeasurePreserving.ae h.special).and
      (measurePreserving_snd.quasiMeasurePreserving.ae k.special)
  constructor
  · exact (ae_map_iff productEdge_continuous.aemeasurable admissible.measurableSet).mpr
      (ha.mono fun _ hp => hp.1.mul hp.2)
  intro m s z x y
  rw [integral_map productEdge_continuous.aemeasurable
    (testBlock_continuous s z x y).aestronglyMeasurable,tested_add,Matrix.mul_apply]
  have hi (r : Cfg n m) (_ : r ∈ Finset.univ) :
      Integrable (fun p : Edge n × Edge n => testBlock s z p.1 x r * testBlock s z p.2 r y)
        (μ.prod ν) := (testBlock_integrable s z x r).mul_prod (testBlock_integrable s z r y)
  calc
    _ = ∫ p, ∑ r, testBlock s z p.1 x r * testBlock s z p.2 r y ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [ha] with p hp
      exact (congrArg (fun M => M x y) (testBlock_mul s z hp.1 hp.2)).trans
        Matrix.mul_apply
    _ = _ := by
      rw [integral_finsetSum _ hi]
      apply Finset.sum_congr rfl
      intro r _
      exact (integral_prod_mul (fun B => testBlock s z B x r)
        (fun B => testBlock s z B r y)).trans
          (congrArg₂ (· * ·) (h.tests m s z x r) (k.tests m s z r y))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
