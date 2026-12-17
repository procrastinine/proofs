import Kpz.ThermalRegister.SpectralGate
import Kpz.ThermalRegister.GradedVertex
import Kpz.ThermalRegister.DualRoots

/-!
# The graded buffer test for Yangian gate families

At any real rapidity, a dual coordinate chart determines the grades
and the weights. The physical tensor product is used only through
its normalized graph labels.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.Setting Kpz.ThermalCurrent

variable {A B} [Nonempty α] {d : ℕ} {V : Rep G (Fin d)}
  {J : Type} [Fintype J] {P : PairSpectrum A V J} {root : J} {z : ℝ → J → ℂ}

lemma vcj_i (U : PairM α β) (X : Mat α) :
    vcj (Complex.I • U) X = vcj U X := by
  rw [vcj_apply,vcj_apply,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,Complex.star_def,Complex.conj_I,neg_mul,
    Complex.I_mul_I,neg_neg,one_smul]

lemma vcj_star_i (U : PairM α β) (X : Mat α) :
    vcj (Complex.I • U)ᴴ X = vcj Uᴴ X := by
  rw [vcj_apply,vcj_apply,conjTranspose_conjTranspose,conjTranspose_conjTranspose,
    conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Complex.star_def,Complex.conj_I,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

variable {Sec : LaxData.Sectors A.T} {g : Fin (Sec.k+1) → ℕ} {D : Fin (Sec.k+1) → ℝ}

theorem Graded.phase {U : PairM α β} (h : Graded (A:=A) Sec g D U) :
    Graded (A:=A) Sec g D (Complex.I • U) := by
  constructor
  · intro i j hij X a b
    rw [vcj_i]
    exact h.forward _ _ hij _ _ _
  · intro i j hij X a b
    rw [vcj_star_i]
    exact h.backward _ _ hij _ _ _
  intro i j hij X Y a b
  rw [vcj_i,vcj_star_i]
  exact h.pair _ _ hij _ _ _ _

variable [NeZero d] {e : Fin (Sec.k+1) → ℝ}
    {hc : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X} {r : ℕ}

theorem spectral_graded (h : P.Labels root z) (u : ℝ)
    (L : Leading (endSpectrum Sec e hc) r) :
    Graded (A:=A) Sec L.grade L.D (spectralGate h u).R := by
  obtain ⟨l⟩ := P.lift_exists h.rational
  exact (L.graded l h.gate (spectral_neg h u)).phase

end Kpz.ThermalRegister
