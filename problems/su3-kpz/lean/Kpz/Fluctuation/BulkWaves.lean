import Kpz.Fluctuation.PoissonGenerator
import Kpz.ModeExclusion.BulkExclusion

/-!
# Characteristic functions of the two measured blocks

For an interval of length N² the spectral expansion of a spin wave
uses precisely the projectors of the normalized block measurement.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open MeasureTheory Kpz.ModeExclusion Kpz.ModeExclusion.Counting Kpz.ModeExclusion.Microscopic
open Kpz.ModeExclusion.Microscopic.Interval Kpz.Yangian.Periodic

open NormedSpace

def oscillation (r x : ℝ) := Complex.exp (x*r*Complex.I)

lemma spectral_exponential {A : Mat α} (hA : A.IsHermitian) (r x : ℝ) :
    expI A r * outcomeProj hA x = oscillation r x • outcomeProj hA x := by
  let +nondep : NormedAlgebra ℚ (Mat α) := .restrictScalars ℚ ℂ _
  let z := (x:ℂ)*r*Complex.I
  have he : SemiconjBy (outcomeProj hA x) (algebraMap ℂ (Mat α) z)
      (r • (Complex.I • A)) := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.smul_mul,outcomeProj_eigen,← Complex.coe_smul,
      smul_smul,smul_smul]
    congr 1
    unfold z
    ring
  have h := he.exp_right.eq.symm
  rw [← algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one] at h
  rw [oscillation,Complex.exp_eq_exp_ℂ]
  exact h

lemma exponential_spectral_sum {A : Mat α} (hA : A.IsHermitian) (r : ℝ) :
    expI A r = ∑ x ∈ outcomeValues hA, oscillation r x • outcomeProj hA x := by
  simp only [← spectral_exponential,← Finset.mul_sum]
  rw [← Finset.sum_coe_sort,outcomeProj_sum,Matrix.mul_one]

def probeWave (q : Mat (Fin d)) (N i : ℕ) (r : ℝ) :=
  emb (↑(i*N^2):ℤ) (N^2) (expI (shortSpin q N) r)

lemma wave_expansion (hh : qᴴ = q) (N i : ℕ) (r : ℝ) :
    probeWave q N i r =
      ∑ x ∈ spinValues hh N, oscillation r x • blockSpectral hh N i x := by
  rw [probeWave,exponential_spectral_sum (shortSpin_herm hh N),emb_sum]
  exact sum_congr rfl fun x _ => emb_smul _ _ _

def wavePair (q : Mat (Fin d)) (N t i j : ℕ) (r : ℝ) :=
  ⟪probeWave q N j r,forward (probeWave q N i r) N t⟫_ℂ

lemma oscillation_pair (r x y : ℝ) :
    conj (oscillation r x) * oscillation r y = oscillation r (y-x) := by
  simp only [oscillation,← Complex.exp_conj,← Complex.exp_add,Complex.ofReal_sub,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  ring

lemma wavePair_sum (hh : qᴴ = q) (N t i j : ℕ) (r : ℝ) :
    wavePair q N t i j r =
      ∑ x ∈ spinValues hh N, ∑ y ∈ spinValues hh N, oscillation r (y-x) *
        ⟪blockSpectral hh N j x,forward (blockSpectral hh N i y) N t⟫_ℂ := by
  simp only [wavePair,wave_expansion hh,forward,map_sum,map_smul,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,← mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm (oscillation r y),oscillation_pair]


lemma oscillation_neg (r x : ℝ) : conj (oscillation (-r) x) = oscillation r x := by
  simp [oscillation,← Complex.exp_conj]

lemma bulk_charFun (hh : qᴴ = q) (N t i j : ℕ) (r : ℝ) :
    charFun (readings (bulkOutcomes hh N t i j) : Measure ℝ) r =
      (wavePair q N t i j r + conj (wavePair q N t i j (-r)))/2 := by
  let M := bulkOutcomes hh N t i j
  change charFun (M.map difference) r = _
  rw [charFun_apply_real, integral_map difference_measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Complex.exp (r*x*Complex.I))
      (M.map difference))]
  unfold M
  rw [integral_bulkOutcomes_smul,wavePair_sum hh,wavePair_sum hh]
  simp only [map_sum,map_mul,oscillation_neg,← Finset.sum_add_distrib,
    div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [difference,mul_comm (r:ℂ)]
  change bulkWeight hh N t i j x y • oscillation r (y-x) = _
  rw [bulkWeight,Complex.real_smul,Complex.re_eq_add_conj]
  ring

end Kpz.Fluctuation
