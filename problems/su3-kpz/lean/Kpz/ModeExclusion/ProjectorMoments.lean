import Kpz.ModeExclusion.ProjectorLaw

/-! # Ordered moments of two projective measurements -/
noncomputable section
open Matrix Finset MeasureTheory Kpz.LaxFamily Kpz.ModeExclusion
open scoped ComplexOrder ENNReal ComplexConjugate

namespace Kpz.Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (V : Matrix ι ι ℂ)


lemma resolve_power (k : ℕ) :
    A ^ k = ∑ x : outcomeValues hA, ((x:ℝ):ℂ)^k • outcomeProj hA x := by
  induction k with
  | zero => simp only [pow_zero,one_smul,outcomeProj_sum]
  | succ k ih =>
    rw [pow_succ',ih,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [Matrix.mul_smul,outcomeProj_eigen,smul_smul,pow_succ]

/-- The later observable is raised to the first power index. -/
lemma outcomeLaw_joint (k l : ℕ) :
    joint (outcomeLaw hA hB V) Prod.snd Prod.fst k l =
      (ntr (A^l * (Vᴴ * B^k * V))).re := by
  rw [joint,integral_outcomeLaw,resolve_power hA l,Finset.sum_mul,ntr_sum,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [resolve_power hB k,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,ntr_sum,Complex.re_sum]
  apply sum_congr rfl
  intro y _
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    ntr_smul,ntr_smul,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,outcomeWeight_eq]
  ring

lemma outcomeLaw_prob (hV : Vᴴ * V = 1) :
    IsProbabilityMeasure (outcomeLaw hA hB V) := by
  have h := outcomeLaw_joint hA hB V 0 0
  simp only [joint,integral_outcomeLaw,pow_zero,mul_one,hV,ntr_one,Complex.one_re] at h
  constructor
  simp only [outcomeLaw,sum_apply,smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => outcomeWeight_nonneg hA hB V p.1 p.2),
    Fintype.sum_prod_type,h,ENNReal.ofReal_one]

lemma outcomeLaw_fst (hV : Vᴴ * V = 1) (k : ℕ) :
    raw (outcomeLaw hA hB V) Prod.fst k = (ntr (A ^ k)).re := by
  simpa only [joint,raw,pow_zero,mul_one,one_mul,hV] using outcomeLaw_joint hA hB V 0 k

lemma outcomeLaw_snd (hV : V * Vᴴ = 1) (k : ℕ) :
    raw (outcomeLaw hA hB V) Prod.snd k = (ntr (B ^ k)).re := by
  have h := outcomeLaw_joint hA hB V k 0
  rw [pow_zero,one_mul,ntr_mul_comm,← Matrix.mul_assoc,hV,one_mul] at h
  simpa only [joint,raw,pow_zero,mul_one] using h

end Kpz.Experiment
