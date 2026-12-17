import Kpz.Profile.ScatterPairCenter
import Kpz.ThermalDefect.TraceNormalization

/-!
# Pair interaction for two arbitrary rectangles

Completeness of the traceless generators gives the cross term of the
quadratic central element, with the scalar contribution of the trace
removed. This uses the same spin normalization as the fundamental gate.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalDefect.Slots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a s b m : ℕ}
  [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)

def tracePart (d a s : ℕ) : ℝ := (a : ℝ)*s/d

omit [Nonempty ι] [Nonempty κ] [NeZero d] in
lemma contracted_pair (M : Matrix (Fin d) (Fin d) ℂ) (A : Matrix κ κ ℂ) :
    ∑ i, ∑ j, auxHom ι κ (R.X i j) * siteHom ι κ (M j i • A) =
      auxHom ι κ (R.action M) * siteHom ι κ A := by
  rw [sum_comm]
  change _ = auxHom ι κ (contract M R.X) * _
  simp only [contract,map_sum,map_smul,sum_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma generator_sum (hS : IsDefiningSU S) (hb : b ≤ d) (i j : Fin d) :
    D.X j i = (∑ c, (S.V.T c j i) • ((2:ℂ) • D.action (S.V.T c))) +
      (1 : Matrix (Fin d) (Fin d) ℂ) j i •
        ((tracePart d b m : ℂ) • (1 : Matrix κ κ ℂ)) := by
  have he : (Matrix.single i j (1:ℂ)).trace = (1 : Matrix (Fin d) (Fin d) ℂ) j i := by
    simpa using Matrix.trace_mul_single (1 : Matrix (Fin d) (Fin d) ℂ) i j (1:ℂ)
  rw [← D.action_unit,D.action_decomposition S hS hb,he]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.trace_mul_single,smul_smul]
    simp [mul_comm]
  · rw [smul_smul,tracePart]
    push_cast
    congr 1
    ring

omit [Nonempty ι] [Nonempty κ] in
lemma basic_pair (M : Matrix ι ι ℂ) (N : Matrix κ κ ℂ) :
    auxHom ι κ M * siteHom ι κ N = M ⊗ₖ N := by
  rw [auxHom_apply,siteHom_apply,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

def traceShift (d a s b m : ℕ) : ℝ := (a:ℝ)*s*tracePart d b m

theorem coupling_eq (hS : IsDefiningSU S) (ha : a ≤ d) (hb : b ≤ d) :
    coupling R.X D.X =
      pairX (unitScale (R.aux S hS ha)) (unitScale (D.aux S hS hb)) +
      (traceShift d a s b m : ℂ) • (1 : PairM ι κ) := by
  have hs : ∀ f : Fin d → Fin d → Fin n → PairM ι κ,
      (∑ i, ∑ j, ∑ c, f i j c) = ∑ c, ∑ i, ∑ j, f i j c := by
    intro f
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
  simp only [Sectors.coupling,generator_sum D hS hb,map_add,Matrix.mul_add,Finset.sum_add_distrib,
    map_sum,Finset.mul_sum]
  rw [hs]
  congr 1
  · rw [pairX_unitScale,pairX,Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [contracted_pair,map_smul,Matrix.mul_smul,basic_pair]
    rfl
  rw [contracted_pair,R.action_one ha,map_smul,map_smul,map_one,map_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,smul_smul,traceShift]
  push_cast
  rfl

end Kpz.ThermalDefect.Slots
