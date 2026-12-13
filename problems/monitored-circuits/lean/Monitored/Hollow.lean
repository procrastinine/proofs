module

public import Monitored.Exterior
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Fourier.ZMod

/-!
# Choosing a measurement basis without revealing a binary prediction

A Fourier basis in the eigenbasis gives the same diagonal expectation
at every outcome. Applying this to a difference of two Gram matrices
preserves a specified probability even after conditioning on the outcome.
-/

@[expose] public section
noncomputable section

open Finset Matrix AddChar
open scoped ComplexConjugate Matrix

namespace Monitored.Local

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem flat_unitary (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ V : Matrix.unitaryGroup I ℂ, ∀ i j,
      conj ((V : Matrix I I ℂ) i j) * (V : Matrix I I ℂ) i j =
        (Fintype.card I : ℂ)⁻¹ := by
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos
  let : NeZero n := ⟨hn.ne'⟩
  let e : I ≃ ZMod n := Fintype.equivOfCardEq (by rw [ZMod.card])
  let c : ℂ := (Real.sqrt n : ℂ)⁻¹
  have hcc : conj c * c = (n : ℂ)⁻¹ := by
    dsimp only [c]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  let F := Matrix.of fun i j => c * ZMod.stdAddChar (e j * e i)
  have hf (i j k : I) :
      conj (F i j) * F i k = (n : ℂ)⁻¹ * ZMod.stdAddChar ((e k - e j) * e i) := by
    simp only [F, Matrix.of_apply, map_mul, ← AddChar.map_neg_eq_conj, sub_eq_add_neg,
      add_mul, neg_mul, AddChar.map_add_eq_mul, ← hcc]
    ring
  have hu : F ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      hf, ← mul_sum, Matrix.one_apply]
    by_cases hjk : j = k
    · subst k
      simp [n, (Nat.cast_ne_zero (R := ℂ)).mpr hn.ne']
    · have h : e k - e j ≠ 0 := sub_ne_zero.mpr (e.injective.ne (Ne.symm hjk))
      have hs : ∑ i : ZMod n, ZMod.stdAddChar ((e k - e j) * i) = 0 :=
        AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
      rw [e.sum_comp (fun i => ZMod.stdAddChar ((e k - e j) * i)), hs, mul_zero, ite_eq_right hjk]
  refine ⟨⟨F, hu⟩, fun i j => ?_⟩
  simpa using hf i j j

theorem hollow {H : Matrix I I ℂ} (hH : H.IsHermitian) (ht : H.trace = 0) :
    ∃ V : Matrix.unitaryGroup I ℂ, ∀ k,
      ((V : Matrix I I ℂ)ᴴ * H * (V : Matrix I I ℂ)) k k = 0 := by
  obtain ⟨F, hF⟩ := flat_unitary I
  let U := hH.eigenvectorUnitary
  let d := (RCLike.ofReal ∘ hH.eigenvalues : I → ℂ)
  have hdiag : (U : Matrix I I ℂ)ᴴ * H * (U : Matrix I I ℂ) = diagonal d := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hd : ∑ j, d j = 0 := by
    rw [← trace_diagonal, ← hdiag, trace_mul_cycle]
    have hU : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 := U.prop.2
    rw [hU, Matrix.one_mul, ht]
  refine ⟨U * F, fun k => ?_⟩
  change (((U : Matrix I I ℂ) * F.val)ᴴ * H * (U.val * F.val)) k k = _
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.val F.val,
    ← Matrix.mul_assoc, Matrix.mul_assoc F.valᴴ _ (H * U.val), ← Matrix.mul_assoc U.valᴴ, hdiag]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, Complex.star_def]
  trans ∑ j, d j * (Fintype.card I : ℂ)⁻¹
  · refine sum_congr rfl fun j _ => ?_
    rw [← hF j k]
    ring
  rw [← sum_mul, hd, zero_mul]

variable {J K : Type*} [Fintype J] [Fintype K]

omit [Nonempty I] in
theorem rotate_mass (A : Matrix J I ℂ) (V : Matrix.unitaryGroup I ℂ) :
    mass (A * V.val) = mass A := by
  apply Complex.ofReal_injective
  rw [mass_gram, mass_gram, conjTranspose_mul, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, show V.val * V.valᴴ = 1 from V.prop.2,
    Matrix.one_mul]

theorem keep_ratio (A : Matrix J I ℂ) (B : Matrix K I ℂ) {p : ℝ}
    (h : mass A = p * mass B) :
    ∃ V : Matrix.unitaryGroup I ℂ, ∀ i,
      colMass (A * V.val) i = p * colMass (B * V.val) i := by
  have hH := (isHermitian_conjTranspose_mul_self A).sub
    ((isHermitian_conjTranspose_mul_self B).smul (show IsSelfAdjoint p from rfl))
  have ht : (Aᴴ * A - p • (Bᴴ * B)).trace = 0 := by
    rw [trace_sub, trace_smul, ← mass_gram, ← mass_gram, Complex.real_smul,
      h, Complex.ofReal_mul, sub_self]
  obtain ⟨V, hv⟩ := hollow hH ht
  refine ⟨V, fun i => ?_⟩
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, colMass_eq, colMass_eq, conjTranspose_mul, conjTranspose_mul]
  have hi := hv i
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, Complex.real_smul, sub_eq_zero] at hi
  simpa only [Matrix.mul_assoc] using hi

end Monitored.Local
