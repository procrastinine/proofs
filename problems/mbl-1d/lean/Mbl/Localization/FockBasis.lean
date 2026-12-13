module

public import Mbl.Localization.Fock
public import Mbl.Localization.Exchange

/-!
# Diagonalizing the occupations on the full spin space

The all-down configuration is a common vacuum for every orthogonal
rotation of the Jordan–Wigner modes. The joint eigenvectors obtained
by filling this vacuum form a square unitary matrix on the spin space.
In this basis every mode occupation is exactly the corresponding
diagonal bit projector.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Mbl.Memory Mbl.Memory.Ising
open scoped Matrix.Norms.L2Operator

namespace Spin

variable {I : Type*} [DecidableEq I] [Fintype I] {p : I → ℤ} {H : Matrix I I ℝ}
    {G : CAR I (Operator I)} {W : Operator I}

/-- The local occupation in the original configuration basis. -/
def bit (i : I) : Operator I := diagonal (fun x : Bits I => if x i then 1 else 0)

theorem bit_eq (hp : Function.Injective p) (i : I) :
    occupation ((fermions hp).c i) = bit i := by
  simp only [occupation, fermions, star_ladder]
  exact ladder_diagonal p i true

/-- A unitary basis transformation identifying all occupations at once. -/
structure FockBasis (G : CAR I (Operator I)) (W : Operator I) : Prop where
  unitary : W ∈ _root_.unitary (Operator I)
  number : ∀ i, coords W (occupation (G.c i)) = bit i

/-- Every normalized common vacuum generates the full basis because
there is exactly one bit string per spin-space dimension. -/
theorem exists_fockBasis {v : Bits I → ℂ} (hv : G.Vacuum v) : ∃ W, FockBasis G W := by
  choose u hu using G.exists_filled hv
  let W : Operator I := Matrix.of fun y x => u x y
  have hw : star W * W = 1 := by
    ext x y
    rw [Matrix.one_apply]
    change star (u x) ⬝ᵥ u y = _
    by_cases h : x = y
    · subst y
      simpa using (hu x).unit
    · simpa [h] using (hu x).orthogonal (hu y) h
  refine ⟨W, Unitary.mem_iff.mpr ⟨hw, mul_eq_one_comm.mp hw⟩, fun i => ?_⟩
  have hn : occupation (G.c i) * W = W * bit i := by
    ext x y
    rw [bit, Matrix.mul_diagonal]
    change (occupation (G.c i) *ᵥ u y) x = u y x * _
    rw [(hu y).action]
    cases hy : y i <;> simp
  rw [coords, Matrix.mul_assoc, hn, ← Matrix.mul_assoc, hw, one_mul]

/-- The vector with every physical spin down. -/
def vacuum (I : Type*) [DecidableEq I] [Fintype I] : Bits I → ℂ :=
  Pi.single (fun _ => false) 1

theorem vacuum_unit : star (vacuum I) ⬝ᵥ vacuum I = 1 := by
  simp [vacuum, dotProduct_single]

theorem vacuum_empty (hp : Function.Injective p) (i : I) :
    (fermions hp).c i *ᵥ vacuum I = 0 := by
  rw [vacuum, Matrix.mulVec_single_one]
  funext x
  have he : flip i x = (fun _ => false) → x i = true := by
    intro ht
    have h := congrFun ht i
    simpa using h
  by_cases hx : x i = true
  · simp [Matrix.col_apply, fermions, ladder, hx]
  · simp [Matrix.col_apply, fermions, ladder, mt he hx]

theorem localized_vacuum (hp : Function.Injective p) (U : Modes H) :
    ((fermions hp).localized U).Vacuum (vacuum I) where
  unit := vacuum_unit
  empty i := by
    change (fermions hp).wave (U.entry (U.assignment i)) *ᵥ vacuum I = _
    simp only [CAR.wave, Matrix.sum_mulVec, Matrix.smul_mulVec, vacuum_empty hp, smul_zero,
      Finset.sum_const_zero]

theorem FockBasis.sign (hW : FockBasis G W) (i : I) :
    coords W (charge (G.c i)) = siteZ i := by
  have he : coords W (occupation (G.c i) + occupation (G.c i)) =
      bit i + bit i := by
    rw [← hW.number]
    simp only [coords, mul_add, add_mul]
  rw [charge, coords_sub, he, coords_one hW.unitary]
  ext x y
  by_cases h : x = y
  · subst y
    cases hx : x i <;> norm_num [bit, siteZ, realDiag, spin, hx]
  · simp [bit, siteZ, realDiag, h]

/-- Occupation sum of the one-particle energies in the given mode order. -/
def energy (e : I → ℝ) (x : Bits I) : ℝ := ∑ i, if x i then e i else 0

theorem FockBasis.energy (hW : FockBasis G W) (e : I → ℝ) :
    coords W (∑ i, e i • occupation (G.c i)) = realDiag (Spin.energy e) := by
  have he : coords W (∑ i, e i • occupation (G.c i)) = ∑ i, e i • bit i := by
    simp only [← hW.number, coords, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [he]
  ext x y
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, bit, realDiag, Spin.energy, Complex.real_smul,
      apply_ite Complex.ofReal, Complex.ofReal_sum]
  · simp [Matrix.sum_apply, bit, realDiag, h]

end Spin

end Mbl.Localization
