import Kpz.Yangian.ExteriorWitness
import Kpz.Yangian.ExteriorSign
import Kpz.Yangian.ClassicalSelection

/-!
# Highest vectors of prescribed parity in a symplectic square

The identification of a primitive exterior space with its dual
turns a projected endomorphism into a tensor. The two-column
operator is highest, and its nonzero coefficient between primitive
monomials ensures that the resulting tensor is nonzero. This proves
that every proposed summand occurs and determines its swap sign.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {N d m n r u v : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J L : Type*} [Fintype I] [Fintype J] [Fintype L] {δ : ℝ}
    {S : TensorSquare V J}

namespace TensorSquare

/-- A nonzero highest tensor which is also an eigenvector of swap
specifies the weight and parity of at least one sector. -/
theorem detect {R : RootBasis V I L} {wt : J → I → ℝ}
    (D : S.pair.HighestSectors R R.H R.E wt)
    {X : Two d} {β : ℝ} {μ : I → ℝ} (hx : X ≠ 0)
    (he : ∀ i, total (R.E i) * X = 0)
    (hw : ∀ a, total (R.H a) * X = (μ a : ℂ) • X)
    (hs : swapM * X = (β : ℂ) • X) :
    ∃ j, wt j = μ ∧ S.ε j = β := by
  have hn : ∃ j, S.P j * X ≠ 0 := by
    by_contra! h
    apply hx
    rw [← one_mul X, ← S.complete, Finset.sum_mul]
    exact Finset.sum_eq_zero (fun j _ => h j)
  obtain ⟨j,hj⟩ := hn
  have h₁ (i : L) : total (R.E i) * (S.P j * X) = 0 := by
    obtain ⟨z,hz⟩ := R.root i
    have hc := (S.inv j).onSite_lc z
    rw [hz, OnSite] at hc
    rw [← mul_assoc, ← hc, mul_assoc, he, mul_zero]
  have h₂ (a : I) : total (R.H a) * (S.P j * X) = (wt j a : ℂ) • (S.P j * X) :=
    D.weight j _ (by change S.P j * (S.P j * X) = _; rw [← mul_assoc, S.idem]) h₁ a
  have uniq {c z : ℝ} (h : (c : ℂ) • (S.P j * X) = (z : ℂ) • (S.P j * X)) : c = z := by
    rw [← sub_eq_zero, ← sub_smul] at h
    exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hj))
  refine ⟨j,funext fun a => uniq ?_,uniq ?_⟩
  · obtain ⟨z,hz⟩ := R.cartan a
    have hc := (S.inv j).onSite_lc z
    rw [hz, OnSite] at hc
    rw [← h₂, ← mul_assoc, ← hc, mul_assoc, hw, mul_smul_comm]
  rw [← smul_mul_assoc, ← S.swap_right j, mul_assoc, hs, mul_smul_comm]

end TensorSquare

/-- The exterior model requires the usual action of the symplectic
algebra on all degrees and vectorization of the primitive block.
Only the coefficients on monomials without a conjugate pair are
used to test that this block is nonzero. -/
structure PrimitiveModel (R : RootBasis V (Fin n) L) (δ : ℝ) (r m : ℕ) where
  F : Fermions m n
  T : F.Transpose
  H : Fin n → One m
  E : L → One m
  project : One m →ₗ[ℂ] Two d
  raising : ∀ i, F.Raising (E i)
  cartan : ∀ t : Fin n, F.CartanAction δ t.val (H t)
  equivariantE : ∀ i M, total (R.E i) * project M = project (adM (E i) M)
  equivariantH : ∀ t M, total (R.H t) * project M = project (adM (H t) M)
  symmetry : ∀ M, swapM * project M = (-1 : ℂ)^r • project (T.op M)
  coefficients : ∀ M, project M = 0 → ∀ X Y, F.Primitive 0 r X →
    F.Primitive 0 r Y → Xᴴ * (M * Y) = 0

namespace PrimitiveModel

variable {R : RootBasis V (Fin n) L} (P : PrimitiveModel R δ r m)

def tensor (u v : ℕ) : Two d := P.project (P.F.product (u-v) 0 (u+v))

theorem nonzero (hv : v ≤ u) (hu : u ≤ r) (hn : r+v ≤ n) :
    P.tensor u v ≠ 0 := by
  obtain ⟨X,Y,hx,hy,h⟩ := P.F.two_column_witness hv hu hn
  exact fun hz => h (P.coefficients _ hz X Y hx hy)

theorem raising_zero (hl : u+v ≤ n) (i : L) :
    total (R.E i) * P.tensor u v = 0 := by
  rw [tensor, P.equivariantE, P.F.raising_zero (P.raising i) _ hl, map_zero]

theorem highest (hl : u+v ≤ n) (t : Fin n) :
    total (R.H t) * P.tensor u v = (Columns.weight n δ u v t : ℂ) • P.tensor u v := by
  rw [tensor, P.equivariantH, P.F.two_column_weight (P.cartan t) hl, map_smul,
    Columns.weight, Complex.ofReal_mul, Complex.ofReal_natCast]

theorem swap (hv : v ≤ u) (hu : u ≤ r) :
    swapM * P.tensor u v = (↑((-1 : ℝ)^((r-u+v)%2)) : ℂ) • P.tensor u v := by
  rw [tensor, P.symmetry, P.T.two_columns hv, map_smul, smul_smul,
    Fermions.physical_sign hu hv]

include P in
theorem occurs {wt : J → Fin n → ℝ} (D : S.pair.HighestSectors R R.H R.E wt)
    (hv : v ≤ u) (hu : u ≤ r) (hn : r+v ≤ n) :
    ∃ j, wt j = Columns.weight n δ u v ∧ S.ε j = (-1 : ℝ)^((r-u+v)%2) :=
  TensorSquare.detect D (P.nonzero hv hu hn) (P.raising_zero (by omega))
    (P.highest (by omega)) (P.swap hv hu)

end PrimitiveModel

end Kpz.Yangian
