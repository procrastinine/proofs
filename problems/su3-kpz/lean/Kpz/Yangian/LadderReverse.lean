import Kpz.Yangian.LadderBlocks

/-!
# Opposite coefficients on the two orientations of a link

Compressing the anticommutator with Y to the outgoing sector at a
single level compares the two orientations directly. The incoming
link from the previous level is absent from that compression.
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

variable (R : Slices α T.base s)

lemma reverse_support {Z : PairM α (Fin d)}
    (he : (T.create R).W * Z + Z * (T.create R).W = 0) (j : ℕ) :
    T.origin j * T.part R Z j (j+1) = T.part R Z j (j+1) ∧
    T.part R Z j (j+1) * T.target j = T.part R Z j (j+1) := by
  let X := T.part R Z j (j+1)
  have hx : T.W (j+1) * Xᴴ + Xᴴ * T.W j = 0 := by
    rw [add_comm (T.W (j+1) * Xᴴ)]
    simpa only [conjTranspose_add,Matrix.conjTranspose_mul,T.W_herm,conjTranspose_zero] using
      congrArg Matrix.conjTranspose (T.part_anti R he j (j+1))
  obtain ⟨hl,hr⟩ := T.adjacent Xᴴ hx
  constructor
  · simpa only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose,origin,block,
      (T.modes j).P.herm] using congrArg Matrix.conjTranspose hr
  simpa only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose,target,block,
    (T.modes (j+1)).P.herm] using congrArg Matrix.conjTranspose hl

lemma opposite_projection (j : ℕ) : T.origin (j+1) * T.target j = 0 := by
  apply (T.modes (j+1)).P.orth
  intro he
  have hh := congrArg (T.modes (j+1)).f he
  rw [(T.link (j+1)).start,(T.link j).finish] at hh
  exact (by decide : (0:Fin 3) ≠ 2) hh

lemma origin_annihilates (s j : ℕ) : (T.F s j)ᴴ * T.origin (j+1) = 0 := by
  have he : T.origin (j+1) * T.F s j = 0 := by
    rw [← T.F_dst s j,← Matrix.mul_assoc,T.opposite_projection,Matrix.zero_mul]
  simpa only [Matrix.conjTranspose_mul,origin,block,(T.modes _).P.herm,conjTranspose_zero] using
    congrArg Matrix.conjTranspose he

lemma Y_out {j : ℕ} (hj : j ≤ s) :
    (T.create R).Y * (T.column R j * T.origin j) = T.column R (j+1) * T.F s j := by
  have h : ((R.tensor d).up (T.F s))ᴴ * T.column R j * T.origin j = 0 := by
    cases j with
    | zero =>
      rw [column,(R.tensor d).down_zero,Matrix.zero_mul]
    | succ k =>
      rw [column,(R.tensor d).down_put _ _ hj,Matrix.mul_assoc,T.origin_annihilates,
        Matrix.mul_zero]
  rw [T.matrix_Y,Slices.joined,← Matrix.mul_assoc,Matrix.add_mul,Matrix.add_mul,h,
    add_zero,column,(R.tensor d).up_put,Matrix.mul_assoc,T.F_src]

lemma Y_in {j : ℕ} (hj : j ≤ s) :
    (T.origin j * (T.column R j)ᴴ) * (T.create R).Y =
    (T.F s j)ᴴ * (T.column R (j+1))ᴴ := by
  simpa only [Matrix.conjTranspose_mul,origin,block,(T.modes j).P.herm,
    (T.create R).hermY] using congrArg Matrix.conjTranspose (T.Y_out R hj)

lemma charge_up (hj : j < s) :
    T.part R (T.create R).Y (j+1) j = T.F s j := by
  have hz := (T.adjacent _ (T.part_anti R (T.create R).anti (j+1) j)).2
  rw [← hz,part,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ ((T.create R).Y),
    Matrix.mul_assoc,T.Y_out R hj.le,← Matrix.mul_assoc,column,(R.tensor d).iso _ hj,
    Matrix.one_mul]

lemma charge_down (hj : j < s) :
    T.part R (T.create R).Y j (j+1) = (T.F s j)ᴴ := by
  simpa only [part,Matrix.conjTranspose_mul,conjTranspose_conjTranspose,
    (T.create R).hermY,Matrix.mul_assoc] using congrArg Matrix.conjTranspose (T.charge_up R hj)

lemma compare {Z : PairM α (Fin d)}
    (hw : (T.create R).W * Z + Z * (T.create R).W = 0)
    (hy : (T.create R).Y * Z + Z * (T.create R).Y = 0) (hj : j < s) :
    (T.F s j)ᴴ * T.part R Z (j+1) j + T.part R Z j (j+1) * T.F s j = 0 := by
  have he := congrArg (fun M => (T.origin j * (T.column R j)ᴴ) * M *
    (T.column R j * T.origin j)) hy
  have hr := (T.adjacent _ (T.part_anti R hw (j+1) j)).2
  have hl := (T.reverse_support R hw j).1
  have h₁ : (T.origin j * (T.column R j)ᴴ) * ((T.create R).Y * Z) *
      (T.column R j * T.origin j) = (T.F s j)ᴴ * T.part R Z (j+1) j := by
    rw [← Matrix.mul_assoc _ (T.create R).Y Z,T.Y_in R hj.le]
    conv_rhs => arg 2; rw [← hr]
    simp only [part,Matrix.mul_assoc]
  have h₂ : (T.origin j * (T.column R j)ᴴ) * (Z * (T.create R).Y) *
      (T.column R j * T.origin j) = T.part R Z j (j+1) * T.F s j := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc Z,T.Y_out R hj.le]
    conv_rhs => arg 1; rw [← hl]
    simp only [part,Matrix.mul_assoc]
  simpa only [Matrix.mul_add,Matrix.add_mul,h₁,h₂,Matrix.mul_zero,Matrix.zero_mul] using he

lemma reverse_scalar {Z : PairM α (Fin d)}
    (hw : (T.create R).W * Z + Z * (T.create R).W = 0)
    (hy : (T.create R).Y * Z + Z * (T.create R).Y = 0)
    (hj : j < s) {z : ℂ} (hf : T.part R Z (j+1) j = z • T.F s j) :
    T.part R Z j (j+1) = -z • (T.F s j)ᴴ := by
  have he := T.compare R hw hy hj
  rw [hf,Matrix.mul_smul,add_comm,← eq_neg_iff_add_eq_zero,← neg_smul,← Matrix.smul_mul] at he
  have hl := (T.reverse_support R hw j).2
  have ht : (T.F s j)ᴴ * T.target j = (T.F s j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,target,block,(T.modes _).P.herm] using
      congrArg Matrix.conjTranspose (T.F_dst s j)
  have e := congrArg (fun M => M * (T.F s j)ᴴ) he
  rw [Matrix.mul_assoc,Matrix.mul_assoc,T.F_to hj.le,Matrix.mul_smul,hl,
    Matrix.mul_smul,Matrix.smul_mul,ht] at e
  exact (smul_right_injective _ (Complex.ofReal_ne_zero.mpr (T.quartic_pos hj).ne')) e

end Kpz.ThermalCurrent.ShortRoot.Ladder
