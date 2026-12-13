import Kpz.Profile.ScatterGaugeTemporalFamily

/-!
# A uniform family of signed time increments

After integration against the reciprocal-square tail, the coefficients
below reproduce the exact residual of the transported time law. The
variance and radius compensate one another in the rapidity variable.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}
  {f : Family e η}

def Envelope (C : Cutoff) (d : ℕ) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/128 → ∀ s : ℝ, |s| ≤ 1 →
    ∀ p ∈ upper, |residual C d ε s p| ≤ B/(1+|p.2|)^4


lemma zone_upper (hp : p ∈ zone) : p ∈ upper := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) hp.1

lemma family_bounded (a : Fin (d-1)) (hp : p ∈ zone) (hM : 8 ≤ M) (hd : (d:ℝ) ≤ M) :
    2*markDenom (timeMark a M p) ≤
      timeScale a*(1+|p.2|)^2*markVariance (timeMark a M p) := by
  have hg := height_pos a
  have hh := scale_pos a
  refine (mul_le_mul_of_nonneg_left (temporal_denom a hp hM hd)
    (by norm_num : (0:ℝ) ≤ 2)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (mark_variance_range a hp hM hd).1 (by positivity)))
  unfold timeScale
  field_simp
  ring_nf
  exact le_rfl

lemma coefficient_size (a : Fin (d-1)) (f : Family e η) (hB : Envelope C d B)
    (hs : |s| ≤ 1) (hp : p ∈ zone) (i : Fin m)
    (hM : 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) :
    |temporalCoeffs C a e N s p i ()| ≤ timeMass a B*N^2/((1+|p.2|)^2*m) := by
  have hm := f.count_pos
  have he := f.pos i
  have hh := hB.1
  have ha := a.isLt
  have hg := mark_variance_pos (by omega : 2 ≤ d) (timeMark a (N*e i) p)
  rw [temporalCoeffs,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (1+|p.2|)),abs_of_pos hg,
    abs_of_pos (by positivity : 0 < m*e i^2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
    (hB.2 (e i) he ((f.small i).trans f.limit) s hs p (zone_upper hp)) (sq_nonneg _))
    (mark_variance_range a hp hM.1 hM.2).2 hg.le (by positivity)) (by positivity)).trans_eq ?_
  unfold timeMass
  field_simp

theorem temporal_scales (a : Fin (d-1)) (f : Family e η) (hB : Envelope C d B)
    (hs : |s| ≤ 1) (hp : p ∈ zone) (hn : 0 < N)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) :
    Scales (temporalMarks a e N p) (temporalCoeffs C a e N s p)
      (timeScale a*(1+|p.2|)^2) (timeMass a B*N^2/((1+|p.2|)^2*m)) (1/(6*m)) := by
  have hm := f.count_pos
  have hl : 1 ≤ (m:ℝ) := by exact_mod_cast f.count
  have hh := scale_pos a
  have hg := mass_pos a hB.1
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  · exact fun i _ => family_bounded a hp (hM i).1 (hM i).2
  · intro i
    simpa using coefficient_size a f hB hs hp i (hM i)
  exact fun i k hik _ _ => f.apart a hp hn hM i k hik

lemma family_upper (a : Fin (d-1)) (f : Family e η) (hp : p ∈ zone) (hn : 0 < N)
    (hM : ∀ i, 8 ≤ N*e i ∧ (d:ℝ) ≤ N*e i) (i : Fin m) (j : Unit) :
    markDenom (temporalMarks a e N p i j) ≤ 9*(N*η)^2*(1+|p.2|)^2 := by
  have he := f.pos i
  exact (temporal_denom a hp (hM i).1 (hM i).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (f.small i) hn.le) _) (by norm_num)) (sq_nonneg _))

end Kpz.Profile.Gauge.Shear
