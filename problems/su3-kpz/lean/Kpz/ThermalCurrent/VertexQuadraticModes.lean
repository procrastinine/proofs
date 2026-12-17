import Kpz.ThermalCurrent.VertexQuadraticTransition

/-!
# The exceptional eigenvalues in adjacent levels

There is no opposite pair within a level. On adjacent levels equality
of the two total Casimirs is possible only for the top and bottom
positions, which have opposite shifted eigenvalues.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

variable {m l : ℕ} {A₀ : Rep G (Fin n)} {A₁ : Rep G (Fin m)} {A₂ : Rep G (Fin l)}
open scoped ComplexOrder

namespace Modes

variable (M : Modes A₀ V s h) (M' : Modes A₁ V (s+1) h)

abbrev spin (_M : Modes A₀ V s h) := Quadratic.shift V A₀.T h
abbrev value (i : M.F) := Chain.mode s h (M.f i)

lemma spin_right (i : M.F) : M.spin * M.P.P i = (M.value i:ℂ) • M.P.P i := by
  change (pairX A₀ V + ((h:ℂ)/2) • 1) * _ = ((Chain.mode s h (M.f i)):ℂ) • _
  rw [← M.eig,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,
    Matrix.add_mul,M.P.eig,Matrix.smul_mul,Matrix.one_mul,add_smul]

lemma spin_left (i : M.F) : M.P.P i * M.spin = (M.value i:ℂ) • M.P.P i := by
  change _ * (pairX A₀ V + ((h:ℂ)/2) • 1) = ((Chain.mode s h (M.f i)):ℂ) • _
  rw [← M.eig,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,
    Matrix.mul_add,M.P.eig_left,Matrix.mul_smul,Matrix.mul_one,add_smul]

theorem no_opposite (hh : 3 ≤ h) (i j : M.F) : M.value i + M.value j ≠ 0 := by
  by_cases hs : s=0
  · simp [value,M.zero hs,Chain.mode,hs]
    linarith
  have hp : (1:ℝ) ≤ s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
  generalize hi : M.f i = a
  generalize hj : M.f j = b
  unfold value
  rw [hi,hj]
  fin_cases a <;> fin_cases b <;> norm_num [Chain.mode] <;> linarith

theorem trivial (hh : 3 ≤ h) (X : PairM (Fin n) (Fin d))
    (ha : M.spin * X + X * M.spin = 0) : X = 0 := by
  apply M.P.blocks_ext
  intro i j
  have he := congrArg (fun Z => M.P.P i * Z * M.P.P j) ha
  have hn : (M.value i:ℂ) + (M.value j:ℂ) ≠ 0 := by exact_mod_cast M.no_opposite hh i j
  simp only [Matrix.mul_zero,Matrix.zero_mul] at he ⊢
  rw [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,M.spin_left,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_assoc (M.P.P i) (X * M.spin),
    Matrix.mul_assoc X M.spin,M.spin_right,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,← add_smul] at he
  exact (smul_eq_zero.mp he).resolve_left hn

theorem only_pair (hh : 3 ≤ h) (i : M.F) (j : M'.F)
    (he : M.value i - M'.value j = 2*s+h) : M.f i = 0 ∧ M'.f j = 2 := by
  have hs : (0:ℝ) ≤ s := by positivity
  unfold value at he
  generalize M.f i = a at *
  generalize M'.f j = b at *
  fin_cases a <;> fin_cases b <;> norm_num [Chain.mode] at * <;> linarith

variable [NeZero n] [NeZero m] [NeZero d] (D : Transition A₀ A₁)
    (h₀ : N*A₀.cT = levelCas s h) (h₁ : N*A₁.cT = levelCas (s+1) h)

include h₀ h₁ in
lemma select (hh : 3 ≤ h) (i : M.F) (j : M'.F)
    (hn : M'.P.P j * D.contracted V * M.P.P i ≠ 0) : M.f i = 0 ∧ M'.f j = 2 := by
  have he := congrArg (fun Z => M'.P.P j * Z * M.P.P i) (D.on_casimir (V:=V))
  rw [← Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,
    M'.P.eig_left,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul] at he
  simp only [Matrix.mul_assoc] at he
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,M.P.eig] at he
  simp only [Matrix.mul_smul,smul_smul,← add_smul] at he
  have hc := smul_left_injective ℂ (show M'.P.P j * (D.contracted V * M.P.P i) ≠ 0 by
    rwa [← Matrix.mul_assoc]) he
  have hr := congrArg Complex.re hc
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero] at hr
  apply M.only_pair M' hh i j
  unfold value
  rw [← M.eig,← M'.eig]
  rw [levelCas] at h₀ h₁
  push_cast at h₁
  linarith

end Modes
end ShortRoot
end Kpz.ThermalCurrent
