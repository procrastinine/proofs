import Kpz.Profile.WaveSquareRadial

/-!
# Exact self-similarity of a marginal edge

The tensor test at any scale follows from the grid law. A dilation
therefore takes an input of duration one to duration equal to the square
of the dilation factor, with all entries realized on one probability space.
-/

noncomputable section

open Matrix Filter MeasureTheory Metric ProbabilityTheory Kpz.Lax Kpz.CurrentBound
open scoped Topology Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table Square.Increments

variable {n m : ℕ} {B : Edge n}

def probeIndex (a b : ℕ) := a*b + a + b

lemma probe_product (a b : ℕ) :
    Disk.probe (probeIndex a b) = Disk.probe a * Disk.probe b := by
  unfold Disk.probe probeIndex
  rw [← Complex.ofReal_mul]
  congr 1
  push_cast
  rw [show ((a:ℝ)*b+a+b+1) = (a+1)*(b+1:ℝ) by ring]
  field_simp

lemma radial_probe (h : Special (Table.value B)) (s : Fin m → Bool) (k : Fin m → ℕ)
    (a c : Cfg n m) (j : ℕ) :
    radialWord s k a c (Disk.probe j) B = testBlock s (probeIndex j ∘ k) B a c := by
  rw [testBlock_tensor s _ h]
  unfold radialWord tpv
  apply Finset.prod_congr rfl
  intro i _
  cases hb : s i <;>
    simp only [radialFactor,hb,Word.promote,Word.signed,Matrix.of_apply,Function.comp_apply,
      probe_product,Bool.false_eq_true,↓reduceIte,show conj (Disk.probe j) = Disk.probe j from Complex.conj_ofReal _]

lemma radial_stretch (h : Special (Table.value B)) (s : Fin m → Bool) (k : Fin m → ℕ)
    (a c : Cfg n m) (r : ℝ) :
    radialWord s k a c r B = testBlock s k (stretch r B) a c := by
  rw [testBlock_tensor s _ (stretch_special h r)]
  unfold radialWord tpv
  apply Finset.prod_congr rfl
  intro i _
  cases hb : s i <;>
    simp only [radialFactor,hb,Word.promote,Word.signed,Matrix.of_apply,stretch_value,
      Complex.conj_ofReal,Bool.false_eq_true,↓reduceIte]

variable [NeZero n] {t : ℝ}

def probeGenerator (n : ℕ) [NeZero n] (t : ℝ) (s : Fin m → Bool) (k : Fin m → ℕ) :=
  (((n:ℝ)+1)*t) • Increments.generator (Word.transfer n s (Word.encode s
    (fun i => Complex.I * Disk.probe (k i))))

lemma tested_real (n : ℕ) [NeZero n] (s : Fin m → Bool) (k : Fin m → ℕ) (r t : ℝ) :
    tested n (r^2*t) s k = Increments.quadratic (probeGenerator n t s k) r := by
  unfold tested Word.limiting Increments.quadratic probeGenerator
  rw [← Complex.ofReal_pow,Complex.coe_smul,← mul_smul,show ((n:ℝ)+1)*(r^2*t) =
    r^2*(((n:ℝ)+1)*t) by ring]
  rfl

lemma tested_probe (n : ℕ) [NeZero n] (s : Fin m → Bool) (k : Fin m → ℕ) (j : ℕ) (t : ℝ) :
    tested n t s (probeIndex j ∘ k) = Increments.quadratic (probeGenerator n t s k) (Disk.probe j) := by
  let r := 1/((j:ℝ)+1)
  change tested n t s _ = Increments.quadratic _ r
  rw [← tested_real]
  have he : (fun i => Complex.I * Disk.probe ((probeIndex j ∘ k) i)) =
      fun i => (r:ℂ) * (Complex.I * Disk.probe (k i)) := by
    funext i
    rw [Function.comp_apply,probe_product,mul_left_comm]
    rfl
  unfold tested
  rw [he,Word.limiting_scale,show r^2*(((n:ℝ)+1)*t) = ((n:ℝ)+1)*(r^2*t) by ring]

theorem Physical.radial (ht : 0 ≤ t) (s : Fin m → Bool) (k : Fin m → ℕ) (a c : Cfg n m) :
    (fun z => ∫ A, radialWord s k a c z (Table.edge false false A)
        ∂(Physical.law n t : Measure (Table n))) =
      fun z => Increments.quadratic (probeGenerator n t s k) z a c := by
  have h := Physical.square n ht
  apply Disk.probe_ext
  · intro z
    have hm := radial_sample (h.local_bound (fun _ => ht)) h.factored (‖z‖+1) s k a c
    exact (hm.first (mem_ball_zero_iff.mpr (lt_add_one _))).differentiableAt
  · exact fun z => (entry_slope (quadratic_first _ z) a c).differentiableAt
  intro j
  rw [← tested_probe]
  refine Eq.trans (b := ∫ A, testBlock s (probeIndex j ∘ k) (Table.edge false false A) a c
    ∂(Physical.law n t : Measure (Table n))) (integral_congr_ae ?_) ?_
  · exact h.factored.mono fun A hA =>
      radial_probe (B:=Table.edge false false A) (hA.special false false) s k a c j
  exact h.tests false m s (fun i => (probeIndex j (k i),a i,c i))

theorem axis_stretch (n : ℕ) [NeZero n] (ht : 0 ≤ t) (r : ℝ) :
    MeasurePreserving (stretch r) (axisLaw n t) (axisLaw n (r^2*t)) := by
  have h := Physical.square n ht
  have hm := (stretch_const (n:=n) r).measurable
  have hu := (h.marginal (fun _ => ht) false false)
  let : IsProbabilityMeasure ((axisLaw n t).map (stretch r)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine ⟨hm,RowLaw.unique ?_ (axis_rowLaw n (mul_nonneg (sq_nonneg r) ht))⟩
  constructor
  · exact (ae_map_iff hm.aemeasurable admissible.measurableSet).mpr
      ((axis_rowLaw n ht).special.mono fun _ hB => stretch_special hB r)
  intro m s k a c
  rw [integral_map hm.aemeasurable (testBlock_continuous s k a c).aestronglyMeasurable,
    ← hu.map_eq,integral_map (f:=fun x => testBlock s k (stretch r x) a c) hu.measurable.aemeasurable
      ((testBlock_continuous s k a c).comp (stretch_const _)).aestronglyMeasurable,
    tested_real,← congrFun (Physical.radial ht s k a c) (r:ℂ)]
  exact integral_congr_ae (h.factored.mono fun A hA =>
    (radial_stretch (B:=Table.edge false false A) (hA.special false false) s k a c r).symm)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
