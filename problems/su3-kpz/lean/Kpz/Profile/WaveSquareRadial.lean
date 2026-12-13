import Kpz.Profile.WaveSquareScaleAxis
import Kpz.Profile.WaveSquareAnalyticSample

/-!
# Analytic continuation of a radial tensor test

The test on an entire matrix path uses conjugate entries at reflected
arguments. It is holomorphic in the common scale even for mixed words.
An identity on the reciprocal integers then determines every real dilation.
-/

noncomputable section

open Matrix Filter MeasureTheory Metric ProbabilityTheory Kpz.Profile.Scatter Kpz.Lax Kpz.CurrentBound
open scoped Topology Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square

namespace Disk.Dominated

lemma prod {Ω X ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Set X} (t : Finset ι) {u : ι → X → Ω → ℂ}
    (h : ∀ i, Dominated μ s (u i)) :
    Dominated μ s (fun z ω => ∏ i ∈ t, u i z ω) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using constant μ s 1
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

end Disk.Dominated

namespace Increments

variable {ι : Type*} [Fintype ι]

lemma entry_slope {g : ℂ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {z : ℂ}
    (h : HasDerivAt g D z) (a b : ι) :
    HasDerivAt (fun w => g w a b) (D a b) z := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hl := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h.tendsto_slope a) b
  simpa only [slope_def_module,Matrix.smul_apply,Matrix.sub_apply] using! hl

lemma entry_second {g : ℂ → Matrix ι ι ℂ} (hd : Differentiable ℂ g) (z : ℂ) (a b : ι) :
    iteratedDeriv 2 (fun w => g w a b) z = deriv (deriv g) z a b := by
  have he : deriv (fun w => g w a b) = fun w => deriv g w a b :=
    funext fun w => (entry_slope (hd w).hasDerivAt a b).deriv
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero,he]
  exact (entry_slope (hd.deriv z).hasDerivAt a b).deriv

end Increments

end Kpz.Profile.UniformColour.Certificate.Square

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Disk Square.Disk.Table

variable {n m : ℕ} {B : Edge n}

def radialFactor (b : Bool) (k : ℕ) (a c : Fin n) (z : ℂ) (B : Edge n) :=
  Word.signed b (Table.value B (Word.signed b z * Disk.probe k) a c)

def radialWord (s : Fin m → Bool) (k : Fin m → ℕ) (a c : Cfg n m) (z : ℂ) (B : Edge n) :=
  ∏ i, radialFactor (s i) (k i) (a i) (c i) z B

lemma radialFactor_regular (h : Special (Table.value B)) (b : Bool) (k : ℕ) (a c : Fin n) :
    Differentiable ℂ (fun z => radialFactor b k a c z B) := by
  have hd : Differentiable ℂ (fun z => Table.value B (z*Disk.probe k) a c) :=
    fun z => (h.analytic (z*Disk.probe k) a c).comp z ((hasDerivAt_id' z).mul_const (Disk.probe k) |>.differentiableAt)
  intro z
  cases b
  · exact hd z
  simpa only [starRingEnd_self_apply] using! (hd (conj z)).conj_conj

lemma radialFactor_continuous (b : Bool) (k : ℕ) (a c : Fin n) (z : ℂ) :
    Continuous (radialFactor b k a c z) := by
  have hh (w : ℂ) := (fixed_value (n:=n) w).matrix_elem a c
  cases b
  · exact hh _
  exact Complex.continuous_conj.comp (hh _)

lemma radial_bound {μ : Measure (Table n)} (h : Local μ) (R : ℝ)
    (b : Bool) (k : ℕ) (a c : Fin n) :
    Dominated μ (ball 0 R) (fun z A => radialFactor b k a c z (Table.edge false false A)) := by
  have hp : Set.MapsTo (fun z => Word.signed b z * Disk.probe k) (ball 0 R) (closedBall 0 R) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff,norm_mul,Word.norm_signed]
    exact (mul_le_of_le_one_right (norm_nonneg z) (Mesh.probe_le k)).trans hz.le
  have hd := (h false false R a c).comp hp
  cases b
  · exact hd
  exact hd.conjugate

lemma radial_sample {μ : Measure (Table n)} [IsProbabilityMeasure μ] (h : Local μ)
    (hf : ∀ᵐ A ∂μ, A.Factorization) (R : ℝ) (s : Fin m → Bool) (k : Fin m → ℕ)
    (a c : Cfg n m) :
    AnalyticSample μ (fun z A => radialWord s k a c z (Table.edge false false A)) 0 R := by
  refine ⟨?_,?_,(Dominated.prod Finset.univ
    (fun i => radial_bound h R (s i) (k i) (a i) (c i))).bound⟩
  · intro z _
    exact ((continuous_finsetProd Finset.univ (fun i _ => radialFactor_continuous
      (s i) (k i) (a i) (c i) z)).comp (edge_continuous false false)).aestronglyMeasurable
  filter_upwards [hf] with A hA
  exact (Differentiable.fun_finsetProd (u:=Finset.univ) (fun i _ => radialFactor_regular (B:=Table.edge false false A)
    (hA.special false false) (s i) (k i) (a i) (c i))).differentiableOn

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
