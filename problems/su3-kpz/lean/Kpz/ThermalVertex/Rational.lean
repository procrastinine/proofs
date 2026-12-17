import Kpz.Yangian.PolynomialGate

/-!
# Persistence of a nonzero matrix element for a rational gate

Restriction of a polynomial matrix to the real axis allows a
polynomial continuation of its adjoint. Consequently if a linear
projection of a conjugated observable is nonzero at one rapidity,
it remains nonzero outside a finite set of rapidities.
-/

noncomputable section
open Matrix Finset Filter Kpz.Yangian
open scoped ComplexConjugate

namespace Kpz.ThermalVertex

variable {ι : Type*} {F : ℂ → Matrix ι ι ℂ}

theorem polynomial_adjoint (h : PolyMatrix F) :
    PolyMatrix (fun z => (F (conj z))ᴴ) := by
  intro i j
  obtain ⟨p,hp⟩ := h j i
  refine ⟨p.map (starRingEnd ℂ),fun z => ?_⟩
  change conj (F (conj z) j i) = _
  have he := Polynomial.eval_map_apply (p := p) (starRingEnd ℂ) (conj z)
  rw [Complex.conj_conj] at he
  exact (congrArg conj (hp _)).trans he.symm

theorem polynomial_nonzero (h : PolyMatrix F) {u : ℝ} (hu : F u ≠ 0) :
    ∀ᶠ x : ℝ in cofinite, F x ≠ 0 := by
  rw [Ne,← Matrix.ext_iff] at hu
  push Not at hu
  obtain ⟨i,j,hij⟩ := hu
  obtain ⟨p,hp⟩ := h i j
  have hn : p ≠ 0 := by
    intro hp'
    apply hij
    change F (u:ℂ) i j = 0
    simpa only [hp',Polynomial.eval_zero] using hp u
  refine eventually_cofinite.mpr
    (((Polynomial.finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn).subset ?_)
  intro x hx
  change ¬ F x ≠ 0 at hx
  change p.eval (x : ℂ) = 0
  exact (hp _).symm.trans (congrFun (congrFun (not_ne_iff.mp hx) i) j)

variable [Fintype ι] [DecidableEq ι] {R : ℝ → Matrix ι ι ℂ}

theorem projected_nonzero (L : LiftGate R) (P : Module.End ℂ (Matrix ι ι ℂ))
    (X : Matrix ι ι ℂ) {u : ℝ} (hu : P ((R u)ᴴ * X * R u) ≠ 0) :
    ∀ᶠ x : ℝ in cofinite, P ((R x)ᴴ * X * R x) ≠ 0 := by
  let F (z : ℂ) := P ((L.num (conj z))ᴴ * X * L.num z)
  have hf : PolyMatrix F :=
    (((polynomial_adjoint L.poly).mul (PolyMatrix.const X)).mul L.poly).map P
  have he (x : ℝ) : F (x:ℂ) =
      star (L.denom.eval (x:ℂ)) • (L.denom.eval (x:ℂ) • P ((R x)ᴴ * X * R x)) := by
    unfold F
    rw [Complex.conj_ofReal,L.clears,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,map_smul,map_smul]
  have h : F u ≠ 0 := by
    rw [he]
    exact smul_ne_zero (star_ne_zero.mpr (L.safe u)) (smul_ne_zero (L.safe u) hu)
  filter_upwards [polynomial_nonzero hf h] with x hx
  intro h'
  apply hx
  rw [he,h',smul_zero,smul_zero]

end Kpz.ThermalVertex
