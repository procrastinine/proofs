import Kpz.Yangian.LadderSelection
import Kpz.Yangian.QuadraticRigidity

/-!
# Matrix blocks of a quadratic ladder

A spin-invariant solution of the anticommutator equation for W
has one scalar degree of freedom from each level to the next.
Contraction with the given raising operator reduces the claim
to Schur's lemma in the corresponding spectral summand.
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

abbrev column (j : ℕ) := (R.tensor d).put j

def part (Z : PairM α (Fin d)) (i j : ℕ) : T.Between i j :=
  (T.column R i)ᴴ * Z * T.column R j

theorem ext_parts {Z Z' : PairM α (Fin d)}
    (he : ∀ i j, i ≤ s → j ≤ s → T.part R Z i j = T.part R Z' i j) :
    Z = Z' := by
  apply (R.tensor d).ext_right
  intro j hj
  apply (R.tensor d).ext_left
  intro i hi
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact he i j hi hj

lemma matrix_W : (T.create R).W = (R.tensor d).diag T.W := by
  change shift V (R.total T.A) h = _
  exact R.tensor_spin T.A V h

lemma matrix_Y : (T.create R).Y = (R.tensor d).joined (T.F s) := by
  change coupling V (R.link (T.arrow s)) = _
  rw [R.tensor_link]
  simp_rw [T.F_eq]

lemma W_col (j : ℕ) : (T.create R).W * T.column R j = T.column R j * T.W j := by
  rw [T.matrix_W]
  exact (R.tensor d).diag_put T.W j

lemma W_row (j : ℕ) : (T.column R j)ᴴ * (T.create R).W = T.W j * (T.column R j)ᴴ := by
  rw [T.matrix_W]
  exact (R.tensor d).diag_row T.W j

lemma part_anti {Z : PairM α (Fin d)}
    (he : (T.create R).W * Z + Z * (T.create R).W = 0) (i j : ℕ) :
    T.W i * T.part R Z i j + T.part R Z i j * T.W j = 0 := by
  have h := congrArg (fun X => (T.column R i)ᴴ * X * T.column R j) he
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul] at h
  rw [← Matrix.mul_assoc,T.W_row,Matrix.mul_assoc (T.column R i)ᴴ (Z * _),
    Matrix.mul_assoc Z,T.W_col] at h
  simp only [part,Matrix.mul_assoc] at h ⊢
  exact h

lemma joint_col (a : Fin N) (j : ℕ) :
    Mixed.pair ((T.create R).T a) (V.T a) * T.column R j =
      T.column R j * generators (T.A j) V a := by
  change ((R.total T.A a) ⊗ₖ (1 : One d) + 1 ⊗ₖ V.T a) * (R.put j ⊗ₖ (1 : One d)) =
    (R.put j ⊗ₖ (1 : One d)) * ((T.A j).T a ⊗ₖ 1 + 1 ⊗ₖ V.T a)
  rw [Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,← mul_kronecker_mul,
    ← mul_kronecker_mul,← mul_kronecker_mul,R.total_put]
  simp only [Matrix.one_mul,Matrix.mul_one]

lemma joint_row (a : Fin N) (j : ℕ) :
    (T.column R j)ᴴ * Mixed.pair ((T.create R).T a) (V.T a) =
      generators (T.A j) V a * (T.column R j)ᴴ := by
  have hh : (Mixed.pair ((T.create R).T a) (V.T a))ᴴ =
      Mixed.pair ((T.create R).T a) (V.T a) := by
    rw [Mixed.pair,conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,
      (T.create R).hermT,V.herm]
  simpa only [Matrix.conjTranspose_mul,hh,generators_herm] using
    congrArg Matrix.conjTranspose (T.joint_col R a j)

lemma part_covariant {Z : PairM α (Fin d)}
    (hc : ∀ a, Commute Z (Mixed.pair ((T.create R).T a) (V.T a))) (i j : ℕ) (a : Fin N) :
    T.part R Z i j * generators (T.A j) V a = generators (T.A i) V a * T.part R Z i j := by
  rw [part,Matrix.mul_assoc,← T.joint_col,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Z,(hc a).eq,← Matrix.mul_assoc,T.joint_row,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

lemma arrow_scalar {Z : T.Between (j+1) j} (hj : j < s)
    (hc : ∀ a, Z * generators (T.A j) V a = generators (T.A (j+1)) V a * Z)
    (hz : T.W (j+1) * Z + Z * T.W j = 0) : ∃ z : ℂ, Z = z • T.F s j := by
  obtain ⟨hl,hr⟩ := T.adjacent Z hz
  have h₁ : T.origin j * (T.F s j)ᴴ = (T.F s j)ᴴ := by
    simpa only [Matrix.conjTranspose_mul,origin,block,(T.modes j).P.herm] using
      congrArg Matrix.conjTranspose (T.F_src s j)
  obtain ⟨v,hv⟩ := (T.modes j).irred (T.link j).i ((T.F s j)ᴴ * Z)
    (by rw [← Matrix.mul_assoc,h₁]) (by rw [Matrix.mul_assoc,hr]) (fun a => by
      change (T.F s j)ᴴ * Z * generators (T.A j) V a =
        generators (T.A j) V a * ((T.F s j)ᴴ * Z)
      rw [Matrix.mul_assoc,hc,← Matrix.mul_assoc,F,conjTranspose_smul,
        Matrix.smul_mul,← (T.step j).contraction_star]
      simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc])
  let q := (quartic s h (width j h):ℂ)
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (T.quartic_pos hj).ne'
  have he := congrArg (fun X => T.F s j * X) hv
  rw [← Matrix.mul_assoc,T.F_to hj.le,Matrix.smul_mul,hl,Matrix.mul_smul,T.F_src] at he
  exact ⟨q⁻¹ * v,by rw [mul_smul,← he,inv_smul_smul₀ hq]⟩

lemma part_step {Z : PairM α (Fin d)}
    (hc : ∀ a, Commute Z (Mixed.pair ((T.create R).T a) (V.T a)))
    (he : (T.create R).W * Z + Z * (T.create R).W = 0) (hj : j < s) :
    ∃ z : ℂ, T.part R Z (j+1) j = z • T.F s j :=
  T.arrow_scalar hj (T.part_covariant R hc _ _) (T.part_anti R he _ _)

end Kpz.ThermalCurrent.ShortRoot.Ladder
