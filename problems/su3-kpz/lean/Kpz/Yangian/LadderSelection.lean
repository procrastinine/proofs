import Kpz.ThermalCurrent.VertexQuadraticAssembly

/-!
# Opposite shifted eigenvalues occur on adjacent levels

Only the first and last columns of the level spectra can be paired
by an operator anticommuting with the shifted coupling. The statement
holds for arbitrary multiplicities of the underlying levels.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.ShortRoot.Ladder

open Quadratic Reduction PairSpectrum

variable {N d s i j : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    {α : Type} [Fintype α] [DecidableEq α]

variable (T : Ladder V h)

abbrev Between (i j : ℕ) := Matrix (T.base i × Fin d) (T.base j × Fin d) ℂ

private lemma mode_opposite (a b : Fin 3)
    (ha : a = 2 → 1 ≤ i) (hb : b = 2 → 1 ≤ j) (hh : 3 ≤ h)
    (he : Chain.mode i h a + Chain.mode j h b = 0) :
    (i = j+1 ∧ a = 2 ∧ b = 0) ∨ (j = i+1 ∧ a = 0 ∧ b = 2) := by
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hj : 0 ≤ (j:ℝ) := by positivity
  have ha' : a = 2 → 1 ≤ (i:ℝ) := fun e => by exact_mod_cast ha e
  have hb' : b = 2 → 1 ≤ (j:ℝ) := fun e => by exact_mod_cast hb e
  fin_cases a <;> fin_cases b <;> norm_num [Chain.mode] at he ha' hb' ⊢
    <;> first | linarith | linarith [show (1:ℝ) ≤ i by exact_mod_cast ha']
              | linarith [show (1:ℝ) ≤ j by exact_mod_cast hb']
              | exact_mod_cast (show (i:ℝ) = j+1 by linarith)
              | exact_mod_cast (show (j:ℝ) = i+1 by linarith)

lemma opposite_level (Z : T.Between i j) (hz : T.W i * Z + Z * T.W j = 0)
    (a : (T.modes i).F) (b : (T.modes j).F)
    (hne : T.block i a * Z * T.block j b ≠ 0) :
    (i = j+1 ∧ (T.modes i).f a = 2 ∧ (T.modes j).f b = 0) ∨
    (j = i+1 ∧ (T.modes i).f a = 0 ∧ (T.modes j).f b = 2) := by
  have he := congrArg (fun X => T.block i a * X * T.block j b) hz
  simp only [block,W,Matrix.mul_zero,Matrix.zero_mul] at he
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,(T.modes i).spin_left,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc _ (Z * _),Matrix.mul_assoc Z,
    (T.modes j).spin_right,Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc,← add_smul] at he
  have e := (smul_eq_zero.mp he).resolve_right hne
  refine mode_opposite _ _ ?_ ?_ T.pos ?_
  · intro hi
    by_contra h
    have hu := (T.modes i).zero (by omega) a
    rw [hu] at hi
    contradiction
  · intro hj
    by_contra h
    have hu := (T.modes j).zero (by omega) b
    rw [hu] at hj
    contradiction
  rw [← Complex.ofReal_add] at e
  exact Complex.ofReal_eq_zero.mp e

lemma split_levels (Z : T.Between i j) :
    ∑ a, ∑ b, T.block i a * Z * T.block j b = Z := by
  simp only [block,← Matrix.mul_sum,(T.modes j).P.complete,Matrix.mul_one,← Matrix.sum_mul,
    (T.modes i).P.complete,Matrix.one_mul]

lemma remote (Z : T.Between i j) (hz : T.W i * Z + Z * T.W j = 0)
    (hi : i ≠ j+1) (hj : j ≠ i+1) : Z = 0 := by
  have h := T.split_levels Z
  rw [← h]
  exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by
    by_contra hn
    rcases T.opposite_level Z hz a b hn with he|he
    · exact hi he.1
    exact hj he.1

lemma adjacent (Z : T.Between (j+1) j) (hz : T.W (j+1) * Z + Z * T.W j = 0) :
    T.target j * Z = Z ∧ Z * T.origin j = Z := by
  classical
  have hs (a : (T.modes (j+1)).F) (b : (T.modes j).F)
      (hne : T.block (j+1) a * Z * T.block j b ≠ 0) :
      a = (T.link j).j ∧ b = (T.link j).i := by
    rcases T.opposite_level Z hz a b hne with ⟨_,ha,hb⟩ | ⟨h,_⟩
    · exact ⟨(T.modes (j+1)).f.injective (ha.trans (T.link j).finish.symm),
        (T.modes j).f.injective (hb.trans (T.link j).start.symm)⟩
    omega
  have he := T.split_levels Z
  rw [Finset.sum_eq_single_of_mem (T.link j).j (mem_univ _),
    Finset.sum_eq_single_of_mem (T.link j).i (mem_univ _)] at he
  · change T.target j * Z * T.origin j = Z at he
    constructor
    · conv_lhs => arg 2; rw [← he]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,(T.modes _).P.idem]
      exact he
    · conv_lhs => arg 1; rw [← he]
      rw [Matrix.mul_assoc _ (T.origin j),(T.modes _).P.idem]
      exact he
  · exact fun b _ hb => by_contra fun hn => hb (hs _ _ hn).2
  exact fun a _ ha => sum_eq_zero fun b _ => by_contra fun hn => ha (hs _ _ hn).1

end Kpz.ThermalCurrent.ShortRoot.Ladder
