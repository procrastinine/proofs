import Kpz.Fluctuation.RowAverage

/-!
# Bounded approximants to the time generator

After scaling the two row parameters by ε, the Poisson weight and the
Jacobian contribute a factor ε⁻³. The imaginary part of each row is
integrated by subtracting the row with reversed orientation.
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

open MeasureTheory Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
variable {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  (hS : IsDefiningSU S) {s k' : ℕ → ℕ} {u z : ℕ → ℝ} {r v ε : ℝ}

open NormedSpace

def imaginaryRow (C : Cutoff) (he : 0 < ε) (i : Fin (d-1)) : Operator d :=
  (-Complex.I/2) • (rowAverage hS C he i true - rowAverage hS C he i false)

def regularized (C : Cutoff) (ε : ℝ) : Operator d :=
  if he : 0 < ε then (((ε^3)⁻¹:ℝ):ℂ) • ∑ i, imaginaryRow hS C he i else 0

def cutoffTime (C : Cutoff) (ε t : ℝ) : Operator d :=
  exp (((t:ℂ)*Complex.I) • regularized hS C ε)

lemma imaginaryRow_star (C : Cutoff) (he : 0 < ε) (i : Fin (d-1)) :
    star (imaginaryRow hS C he i) = imaginaryRow hS C he i := by
  simp only [imaginaryRow,star_smul,star_sub,rowAverage_adjoint,Bool.not_true,Bool.not_false,
    Complex.star_def,map_div₀,map_neg,Complex.conj_I,map_ofNat,neg_neg]
  rw [neg_div,neg_smul,← smul_neg,neg_sub]

theorem regularized_selfAdjoint (C : Cutoff) (ε : ℝ) :
    IsSelfAdjoint (regularized hS C ε) := by
  unfold IsSelfAdjoint regularized
  split
  · simp only [star_smul,star_sum,imaginaryRow_star,Complex.star_def,Complex.conj_ofReal]
  · exact star_zero _

theorem cutoffTime_unitary (C : Cutoff) (ε t : ℝ) :
    cutoffTime hS C ε t ∈ unitary (Operator d) := by
  let +nondep : NormedAlgebra ℚ (Operator d) := .restrictScalars ℚ ℂ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  apply (regularized_selfAdjoint hS C ε).smul_mem_skewAdjoint
  rw [skewAdjoint.mem_iff,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,mul_neg]

lemma regularized_commutes (C : Cutoff) (ε : ℝ) {T : Operator d}
    (hc : ∀ (he : 0 < ε) i o, Commute (rowAverage hS C he i o) T) :
    Commute (regularized hS C ε) T := by
  unfold regularized
  split
  · rename_i he
    refine Commute.smul_left (Commute.sum_left _ _ _ fun i _ => ?_) _
    exact ((hc he i true).sub_left (hc he i false)).smul_left _
  · exact Commute.zero_left _

theorem regularized_commute (C D : Cutoff) (ε δ : ℝ) :
    Commute (regularized hS C ε) (regularized hS D δ) := by
  refine regularized_commutes hS C ε fun he i o => Commute.symm ?_
  refine regularized_commutes hS D δ fun hd j l => ?_
  exact averages_commute hS D hd j l C he i o

theorem cutoffTime_shift (C : Cutoff) (ε t : ℝ) (hb : Located b) (x : Space d) :
    cutoffTime hS C ε t (shift d hb x) = shift d hb (cutoffTime hS C ε t x) := by
  have h := regularized_commutes hS C ε (T:=(shift d hb).toContinuousLinearMap)
    (fun he i o => rowAverage_shift hS C he i o hb)
  exact DFunLike.congr_fun (h.smul_left ((t:ℂ) * Complex.I)).exp_left.eq x

end Kpz.Fluctuation
