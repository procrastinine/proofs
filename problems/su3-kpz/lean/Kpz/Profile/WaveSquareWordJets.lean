import Kpz.Profile.WaveSquareDilation

/-!
# Jets of tensor observables

For each unstarred matrix word the first derivative at the origin has
zero mean. Its second derivative has the same mean as that of a single
random line with a known time factor. A word of length two will give
the covariance of two first derivatives.
-/

noncomputable section

open Matrix Filter MeasureTheory Metric ProbabilityTheory Kpz.Lax Kpz.CurrentBound Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table Square.Increments

variable {n m : ℕ} [NeZero n]

namespace Physical

abbrev unitMeasure (n : ℕ) [NeZero n] := (law n 1 : Measure (Table n))

def raw (a c : Cfg n m) (z : ℂ) (A : Table n) := ∏ i, A.read false false z (a i) (c i)

def thin (a c : Cfg n m) (z : ℂ) (P : Plane (Fin n)) :=
  ∏ i, patch P.val (z*Complex.I) (a i) (c i)

omit [NeZero n] in
lemma raw_radial (a c : Cfg n m) (z : ℂ) (A : Table n) :
    raw a c z A = radialWord (fun _ => false) (fun _ => 0) a c z (Table.edge false false A) := by
  simp [raw,radialWord,radialFactor,Word.signed,Disk.probe,edge_value]

omit [NeZero n] in
lemma thin_site (a c : Cfg n m) (z : ℂ) (P : Plane (Fin n)) :
    thin a c z P = Word.site (fun _ => false) (fun _ => Complex.I) z P a c := rfl

lemma raw_sample (a c : Cfg n m) :
    AnalyticSample (unitMeasure n) (raw a c) 0 1 := by
  have h := square n (t:=1) zero_le_one
  simp_rw [show raw a c = _ from funext fun z => funext fun A => raw_radial a c z A]
  exact radial_sample (h.local_bound (fun _ => zero_le_one)) h.factored 1 _ _ _ _

lemma thin_sample (a c : Cfg n m) :
    AnalyticSample (lineLaw n) (thin a c) 0 1 := by
  have hh : Continuous (fun p : ℂ × Plane (Fin n) => thin a c p.1 p.2) := by
    simp_rw [thin_site]
    exact (Word.site_continuous (fun _ => false) a c).comp
      (f := fun p : ℂ × Plane (Fin n) => (((fun _ => Complex.I),p.1),p.2))
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  refine ⟨fun z _ => (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable,
    .of_forall fun P => (Word.site_regular (fun _ => false) (fun _ => Complex.I) P a c).differentiableOn,?_⟩
  have hs := (isCompact_closedBall (0:ℂ) 1).prod (isCompact_univ (X := Plane (Fin n)))
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hh.continuousOn
  exact ⟨fun _ => M,integrable_const _,.of_forall fun P z hz =>
    hM (z,P) ⟨ball_subset_closedBall hz,Set.mem_univ _⟩⟩

def single (n m : ℕ) [NeZero n] :=
  Word.transfer n (m:=m) (fun _ => false) (fun _ => Complex.I)

lemma raw_mean (a c : Cfg n m) :
    (fun z => ∫ A, raw a c z A ∂unitMeasure n) =
      fun z => Increments.quadratic (((n:ℝ)+1) • Increments.generator (single n m)) z a c := by
  have he := radial (t:=1) zero_le_one (fun _ => false) (fun _ => 0) a c
  simp_rw [show raw a c = _ from funext fun z => funext fun A => raw_radial a c z A]
  simpa only [probeGenerator,mul_one,Disk.probe,Nat.cast_zero,zero_add,div_one,Complex.ofReal_one,
    Word.encode,Word.signed,Bool.false_eq_true,↓reduceIte] using! he

lemma first (a c : Cfg n m) :
    (∫ A, deriv (fun z => raw a c z A) 0 ∂unitMeasure n) = 0 := by
  have he := ((raw_sample a c).first (mem_ball_self zero_lt_one)).deriv
  rw [raw_mean] at he
  have hm := (entry_slope
    (quadratic_first (((n:ℝ)+1) • Increments.generator (single n m)) 0) a c).deriv
  rw [hm] at he
  simpa only [mul_zero,zero_smul,Matrix.zero_apply] using! he.symm

lemma second (a c : Cfg n m) :
    (∫ A, iteratedDeriv 2 (fun z => raw a c z A) 0 ∂unitMeasure n) =
      ((n:ℂ)+1) * ∫ P, iteratedDeriv 2 (fun z => thin a c z P) 0 ∂lineLaw n := by
  let D := ((n:ℝ)+1) • Increments.generator (single n m)
  have hd : Differentiable ℂ (single n m) := (Word.response n _).regular _
  have hq : Differentiable ℂ (Increments.quadratic D) :=
    fun z => (Increments.quadratic_first D z).differentiableAt
  rw [← (raw_sample a c).second (mem_ball_self zero_lt_one),raw_mean,
    ← (thin_sample a c).second (mem_ball_self zero_lt_one)]
  change iteratedDeriv 2 (fun z => Increments.quadratic D z a c) 0 =
    (n+1:ℂ) * iteratedDeriv 2 (fun z => single n m z a c) 0
  rw [entry_second hq,entry_second hd]
  refine (congrArg (fun A : Word.Algebra n m => A a c) (Increments.quadratic_second D)).trans ?_
  simp only [D,Increments.generator,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
  push_cast
  ring_nf
  rfl

end Physical

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
