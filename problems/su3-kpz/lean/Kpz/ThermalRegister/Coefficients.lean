import Kpz.ThermalRegister.Words
import Kpz.ThermalCurrent.Contraction

/-!
# Physical matrix elements of the sector transitions

The projections of the register matrix units give a Parseval frame
in each sector. On this frame the transition probabilities are sums
of physical squares. Under reversal the physical matrices pass to
their adjoints. Closure of the sectors under adjoint then restores
the order of the factors inside the squares.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unit (p : α × α) : Matrix α α ℂ := Matrix.single p.1 p.2 1

theorem unit_star (p : α × α) : (unit p)ᴴ = unit p.swap := by
  simp [unit, Matrix.conjTranspose_single]

theorem pairing_unit (p : α × α) (Y : Matrix α α ℂ) : pairing (unit p) Y = Y p.1 p.2 :=
  trace_single_mul _ _ _

/-- Matrix element between two register operators, leaving the physical
index free. -/
def element (Z : Matrix (α × ι) (α × ι) ℂ) (X : Matrix α α ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => pairing X (blkM Z a b)

theorem element_apply (Z : Matrix (α × ι) (α × ι) ℂ) (X : Matrix α α ℂ) (a b : ι) :
    element Z X a b = pairing X (blkM Z a b) := rfl

theorem element_unit (Z : Matrix (α × ι) (α × ι) ℂ) (p : α × α) (a b : ι) :
    element Z (unit p) a b = Z (p.1,a) (p.2,b) := by
  rw [element_apply, pairing_unit]; rfl

theorem element_star (Z : Matrix (α × ι) (α × ι) ℂ) (X : Matrix α α ℂ) :
    (element Z X)ᴴ = element Zᴴ Xᴴ := by
  ext a b
  rw [conjTranspose_apply, element_apply, element_apply, pairing_swap, blkM_star, pairing,
    pairing, conjTranspose_conjTranspose, Matrix.trace_mul_comm]

theorem element_parseval (Z Z' : Matrix (α × ι) (α × ι) ℂ) :
    ptrA (Zᴴ * Z') = (Fintype.card α : ℂ)⁻¹ •
      ∑ p : α × α, (element Z (unit p))ᴴ * element Z' (unit p) := by
  ext a b
  simp only [ptrA, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, element_unit]
  congr 1
  exact Finset.sum_comm

theorem vcj_star (U : Matrix (α × ι) (α × ι) ℂ) (X : Matrix α α ℂ) :
    (vcj U X)ᴴ = vcj U Xᴴ := by
  rw [vcj_apply, vcj_apply, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc]

variable {A}
variable (Sec : LaxData.Sectors A.T)

/-- Invariance under taking adjoints. Distinct Casimir eigenvalues
suffice for this property. -/
def starClosed (Sec : LaxData.Sectors A.T) : Prop :=
  ∀ j (X : Matrix α α ℂ), Sec.P j Xᴴ = (Sec.P j X)ᴴ

theorem Ratios.closed (B : Ratios A Sec) (he : Function.Injective B.eigen) :
    starClosed (A := A) Sec := by
  have h (j l : Fin (Sec.k+1)) (hne : j ≠ l) (X : Matrix α α ℂ) :
      Sec.P j (Sec.P l X)ᴴ = 0 := by
    have hh (Y : Matrix α α ℂ) : Sec.P j (A.cas Y) = A.cas (Sec.P j Y) := by
      change Sec.P j (∑ b, adM (A.T b) (adM (A.T b) Y)) =
        ∑ b, adM (A.T b) (adM (A.T b) (Sec.P j Y))
      simp only [map_sum, Sec.P_adM]
    have eq := hh (Sec.P l X)ᴴ
    rw [A.cas_conjTranspose, B.cas, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      map_smul, B.cas] at eq
    have hn : (B.eigen l:ℂ) ≠ B.eigen j := fun heq =>
      hne (he (Complex.ofReal_injective heq.symm))
    have hh' := sub_eq_zero.mpr eq
    rw [← sub_smul] at hh'
    exact (smul_eq_zero.mp hh').resolve_left (sub_ne_zero.mpr hn)
  intro j X
  have ht : Sec.P j (Sec.P j X)ᴴ = (Sec.P j X)ᴴ := by
    conv_rhs => rw [← Sec.sum_apply (Sec.P j X)ᴴ]
    rw [sum_eq_single j]
    · intro l _ hl
      exact h l j hl X
    · simp
  conv_lhs => rw [← Sec.sum_apply X]
  rw [conjTranspose_sum, map_sum, sum_eq_single j, ht]
  · intro l _ hl
    exact h j l (Ne.symm hl) X
  · simp

/-- Transition from the projection of matrix unit `p` in sector `i`
to that of `q` in sector `j`. -/
def amplitude (U : Matrix (α × ι) (α × ι) ℂ) (i j : Fin (Sec.k+1)) (p q : α × α) :=
  element (vcj U (Sec.P i (unit p))) (Sec.P j (unit q))

theorem element_projection (Z : Matrix (α × ι) (α × ι) ℂ) (i : Fin (Sec.k+1))
    (X : Matrix α α ℂ) :
    element (liftL (Sec.P i) Z) X = element Z (Sec.P i X) := by
  ext a b
  rw [element_apply, element_apply, blkM_liftL, pairing_proj A]

variable {Sec}
theorem starClosed.amplitude_star (h : starClosed (A := A) Sec)
    (U : Matrix (α × ι) (α × ι) ℂ) (i j : Fin (Sec.k+1)) (p q : α × α) :
    (amplitude (A := A) Sec U i j p q)ᴴ = amplitude (A := A) Sec U i j p.swap q.swap := by
  rw [amplitude, amplitude, element_star, vcj_star, ← h, ← h, unit_star, unit_star]

theorem reversible.amplitude_pair [NeZero d] {D : Fin (Sec.k+1) → ℝ} {R : Gate α d}
    (h : reversible (A := A) R Sec D) {n : ℕ} (i j : Fin (Sec.k+1)) (p q : α × α) :
    (D j:ℂ) • amplitude (A := A) Sec (R.Ug (r := n)) i j p q =
    (D i:ℂ) • (amplitude (A := A) Sec (R.Ug (r := n))ᴴ j i q p)ᴴ := by
  ext a b
  have he := congrArg star (h.row a b (unit p) (unit q) i j)
  simp only [star_mul', pairing_swap] at he
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at he
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, conjTranspose_apply,
    amplitude, amplitude, element_apply, element_apply, pairing_swap]
  exact he

end Kpz.ThermalRegister
