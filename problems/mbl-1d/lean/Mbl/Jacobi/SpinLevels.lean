module

public import Mbl.Jacobi.Spin

/-!
# Continuous many-body levels and diagonal changes of phase

The list of all occupation energies varies continuously through
degeneracies. A sample-independent change of basis by arbitrary phases
on the spin configurations leaves the field operators fixed.
-/

@[expose] public section
noncomputable section

open Function Matrix Finset

namespace Mbl

open Memory Memory.Ising Mbl.Localization Probability

namespace Probability.HasLevels

variable {J : Type*} [Fintype J] [DecidableEq J]
    {H U : Matrix J J ℂ} {e : J → ℝ}

theorem add_scalar (h : HasLevels H e) (c : ℝ) :
    HasLevels (H + c • (1 : Matrix J J ℂ)) (fun a => e a + c) := by
  obtain ⟨W,hW,he⟩ := h
  refine ⟨W,hW,?_⟩
  have ht : coords W (H + c • (1 : Matrix J J ℂ)) =
      coords W H + c • coords W 1 := by
    simp only [coords, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [ht, he, coords_one hW]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [realDiag, Complex.real_smul]
  · simp [realDiag, hij]

theorem conjugate (h : HasLevels H e) (hU : U ∈ unitary (Matrix J J ℂ)) :
    HasLevels (coords U H) e := by
  obtain ⟨W,hW,he⟩ := h
  refine ⟨star U * W, (unitary _).mul_mem (Unitary.star_mem hU) hW, ?_⟩
  have ht : coords (star U * W) (coords U H) =
      coords W (coords (star U) (coords U H)) := by
    simp only [coords, star_mul, Matrix.mul_assoc]
  rw [ht, coords_inv hU, he]

end Probability.HasLevels

namespace Jacobi

variable {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}

/-- Changing all onsite fields at once perturbs each ordered level by
at most their largest change. -/
theorem levels_lipschitz (hA : A.IsHermitian) (a : J) :
    LipschitzWith 1 (fun x => levels hA x a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have ht (x y : J → ℝ) : levels hA x a - levels hA y a ≤ dist x y := by
    rw [sub_le_iff_le_add', dist_eq_norm]
    apply levels_le
    intro i
    have hh := norm_le_pi_norm (x - y) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at hh
    exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hh)
  exact ⟨ht x y, (ht y x).trans_eq (dist_comm y x)⟩

/-- A diagonal phase transformation on a finite configuration space. -/
def gauge (p : J → unitary ℂ) : Matrix J J ℂ := diagonal (fun j => (p j : ℂ))

lemma gauge_unitary (p : J → unitary ℂ) : gauge p ∈ unitary (Matrix J J ℂ) := by
  rw [Unitary.mem_iff, gauge, star_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  have hl (j : J) : star (p j : ℂ) * (p j : ℂ) = 1 := (Unitary.mem_iff.mp (p j).property).1
  have hr (j : J) : (p j : ℂ) * star (p j : ℂ) = 1 := (Unitary.mem_iff.mp (p j).property).2
  simp_rw [hl, hr]
  exact ⟨diagonal_one,diagonal_one⟩

lemma gauge_diagonal (p : J → unitary ℂ) (d : J → ℝ) :
    coords (gauge p) (realDiag d) = realDiag d := by
  rw [coords, gauge, realDiag, star_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_right_comm, (Unitary.mem_iff.mp (p i).property).1, one_mul]

lemma exchange_diagonal (x : J → ℝ) :
    Spin.exchange (diagonal x) = realDiag (Spin.energy x) := by
  have he (i : J) : star (Spin.lower i) * Spin.lower i = Spin.bit i := by
    simp only [Spin.lower, Spin.star_ladder]
    exact Spin.ladder_diagonal (fun _ => 0) i true
  simp only [Spin.exchange, diagonal_apply, ite_smul, zero_smul,
    sum_ite_eq, mem_univ, ite_true, he]
  ext p q
  by_cases hp : p = q
  · subst q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Spin.bit, diagonal_apply_eq, realDiag,
      Spin.energy, Complex.ofReal_sum, Complex.real_smul]
    refine sum_congr rfl fun i _ => ?_
    cases p i <;> simp
  · simp [Matrix.sum_apply, Spin.bit, realDiag, hp]

namespace Chain

variable {n : ℕ} (A : Chain n)

theorem spinLevels_continuous (a : Bits (Fin n)) :
    Continuous (fun x => A.spinLevels x a) := by
  unfold spinLevels Spin.energy
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases ha : a i = true
  · simp only [ha, ite_true]
    exact (levels_lipschitz A.hopping_hermitian i).continuous
  · simp only [ha]
    exact continuous_const

theorem spin_split (x : Fin n → ℝ) :
    A.spin x = Spin.exchange A.hopping + realDiag (Spin.energy x) := by
  rw [spin, ← exchange_diagonal]
  simp only [Spin.exchange, Matrix.add_apply, add_smul, sum_add_distrib]

/-- Independent phases on all configurations can introduce hopping
phases that depend on the other occupations. -/
def twistedSpin (p : Bits (Fin n) → unitary ℂ) (x : Fin n → ℝ) :=
  coords (gauge p) (Spin.exchange A.hopping) + realDiag (Spin.energy x)

theorem twistedSpin_levels (p : Bits (Fin n) → unitary ℂ) (x : Fin n → ℝ) :
    HasLevels (A.twistedSpin p x) (A.spinLevels x) := by
  have h := (A.spin_diagonalization x).conjugate (gauge_unitary p)
  have hsplit : coords (gauge p) (A.spin x) = A.twistedSpin p x := by
    rw [A.spin_split, twistedSpin]
    conv_rhs => rhs; rw [← gauge_diagonal p (Spin.energy x)]
    simp only [coords, mul_add, add_mul]
  rwa [hsplit] at h

end Chain

end Jacobi

end Mbl
