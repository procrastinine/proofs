import Kpz.Yangian.Cominuscule
import Kpz.Yangian.SymplecticSquare
import Kpz.Yangian.SpinorSquare
import Kpz.Yangian.SmallSquares
import Kpz.Yangian.Scattering
import Kpz.Yangian.Families

/-!
# All interactions on a square with consistent phases

Every orthogonal decomposition resolving the swap has a symmetric
summand. Normalize the rational phases there. The logarithmic
derivative at zero then generates the bond with Casimir edge
constant eight. Among all invariant Hermitian interactions, the
test fixes its scale and leaves only a real scalar shift.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {n : ℕ} {I J : Type*} [Fintype I] [Fintype J]

theorem TensorSquare.symmetric_root [NeZero d] (S : TensorSquare V J) :
    ∃ j, S.ε j = 1 := by
  have hn : ∃ j, S.P j (0,0) (0,0) ≠ 0 := by
    by_contra! h
    have he := congrFun (congrFun S.complete (0,0)) (0,0)
    simp [Matrix.sum_apply,h] at he
  obtain ⟨j,hj⟩ := hn
  have he := congrFun (congrFun (S.swap j) (0,0)) (0,0)
  rw [swapM_mul_apply,Matrix.smul_apply,smul_eq_mul] at he
  have hh : (S.ε j : ℂ) = 1 := mul_right_cancel₀ hj (he.symm.trans (one_mul _).symm)
  exact ⟨j,by exact_mod_cast hh⟩

/-- A tensor square with a normalized solution of the ratio equations.
Rationality, regularity and the Yang--Baxter identity are consequences. -/
structure RationalSquare (V : Rep G (Fin d)) where
  size : ℕ
  S : TensorSquare V (Fin size)
  root : Fin size
  z : ℝ → Fin size → ℂ
  labels : S.pair.Labels root z
  symmetric : S.ε root = 1

namespace RationalSquare

variable [NeZero d]

theorem of_chart {S : TensorSquare V (Fin n)} {C : Coordinates (Fin n) I}
    (h : C.Matches S.pair) : Nonempty (RationalSquare V) := by
  obtain ⟨r,hr⟩ := S.symmetric_root
  exact ⟨n,S,r,C.labels r,h.phases r,hr⟩

variable (Q : RationalSquare V)

def h8 : Two d := Q.S.bond fun j => (PairSpectrum.energy Q.z j).re

def R (u : ℝ) : Two d := Q.S.pair.op (Q.z u)

omit [NeZero d] in
theorem herm : Q.h8ᴴ = Q.h8 := Q.S.bond_herm _

omit [NeZero d] in
theorem invariant : Invariant V Q.h8 := Q.S.bond_inv _

theorem test (y : Fin N → ℝ) : Test V Q.h8 2 (V.act y) := by
  have h := Q.S.rule_test (TensorSquare.energy_rule Q.labels) y
  norm_num at h
  exact h

omit [NeZero d] in
theorem regular : Q.R 0 = swapM := TensorSquare.regular_at_zero Q.labels Q.symmetric

theorem derivative : Complex.I • ((swapM : Two d) * deriv Q.R 0) = Q.h8 :=
  TensorSquare.physical_generator Q.labels Q.symmetric

theorem braid (u v w : ℝ) :
    emb12 (Q.R (u-v)) * emb13 (Q.R (u-w)) * emb23 (Q.R (v-w)) =
    emb23 (Q.R (v-w)) * emb13 (Q.R (u-w)) * emb12 (Q.R (u-v)) :=
  Q.S.pair.yang_baxter Q.S.pair Q.S.pair Q.labels.continuous Q.labels.continuous
    Q.labels.continuous Q.labels.ratios Q.labels.ratios Q.labels.ratios u v w

def interaction (σ μ : ℝ) : Two d := ((σ/2 : ℝ) : ℂ) • Q.h8 + (μ : ℂ) • 1

omit [NeZero d] in
lemma interaction_herm (σ μ : ℝ) : (Q.interaction σ μ)ᴴ = Q.interaction σ μ := by
  simp [interaction,conjTranspose_add,conjTranspose_smul,Q.herm]

omit [NeZero d] in
lemma interaction_invariant (σ μ : ℝ) : Invariant V (Q.interaction σ μ) := by
  intro a
  change Q.interaction σ μ * total (V.T a) = total (V.T a) * Q.interaction σ μ
  rw [interaction,add_mul,mul_add,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    one_mul,mul_one,Q.invariant.onSite a]

theorem interaction_test (σ μ : ℝ) (y : Fin N → ℝ) :
    Test V (Q.interaction σ μ) σ (V.act y) := by
  simpa only [interaction,div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    using (Q.test y).affine (σ/2) (μ : ℂ)

/-- The solution set includes all invariant Hermitian bonds,
without a diagonality assumption on the unknown bond. -/
theorem classify {h : Two d} {σ : ℝ} {y : Fin N → ℝ} (hy : y ≠ 0) :
    (Invariant V h ∧ hᴴ = h ∧ Test V h σ (V.act y)) ↔ ∃ μ, h = Q.interaction σ μ := by
  constructor
  · rintro ⟨hi,hh,ht⟩
    obtain ⟨z,hz⟩ := ((Q.test y).classify Q.invariant hy (by norm_num) hi hy).mp ht
    rw [hz,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,Q.herm,
      Complex.star_def,Complex.conj_ofReal,conjTranspose_one] at hh
    have he := smul_left_injective ℂ (one_ne_zero : (1 : Two d) ≠ 0) (add_left_cancel hh)
    refine ⟨z.re,?_⟩
    rw [interaction,Complex.conj_eq_iff_re.mp he]
    exact hz
  rintro ⟨μ,rfl⟩
  exact ⟨Q.interaction_invariant _ _,Q.interaction_herm _ _,Q.interaction_test _ _ _⟩

end RationalSquare

end Kpz.Yangian
