module

public import Mbl.Localization.Majorana
public import Mbl.Localization.Filtered
public import Mbl.Localization.MinorInverse

/-!
# Norms and currents of fermionic waves

Expanding the annihilation operator in the normal modes shows that
commuting with the quadratic Hamiltonian multiplies each coefficient by
one energy. Thus a bound on the one-particle energies, without a factor
for the number of particles or sites, controls the commutator.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

variable {I D : Type*} [DecidableEq I] [Fintype I] [CStarAlgebra D]
    {H : Matrix I I ℝ} {M δ : ℝ}

namespace Modes

/-- Coordinates of a real vector in an orthonormal basis of modes. -/
def project (U : Modes H) (u : I → ℝ) (a : I) := ∑ i, u i * U.entry a i

theorem project_sq (U : Modes H) (u : I → ℝ) :
    ∑ a, U.project u a ^ 2 = ∑ i, u i ^ 2 := by
  simpa only [project, dotProduct, mul_comm] using U.parseval u

/-- Squared Euclidean row norm of a spectral filter. -/
theorem filtered_row (U : Modes H) (e : I → ℝ) (i : I) :
    ∑ j, U.filtered e i j ^ 2 = ∑ a, (e a * U.entry a i) ^ 2 := by
  have h (a : I) : U.project (U.filtered e i) a = e a * U.entry a i :=
    congrFun ((U.refilter e).eigen a) i
  rw [← U.project_sq (U.filtered e i)]
  simp only [h]

end Modes

namespace CAR

variable (F : CAR I D)

/-- A fermionic wave is bounded by the Euclidean norm of its coefficients. -/
theorem wave_bound {u : I → ℝ} (hδ : 0 ≤ δ) (hu : ∑ i, u i ^ 2 ≤ δ ^ 2) :
    ‖F.wave u‖ ≤ δ := by
  have hm := le_of_sq_le_sq ((F.majorana_bound u).trans hu) hδ
  have hp := le_of_sq_le_sq ((F.partner_bound u).trans hu) hδ
  have h := (norm_sub_le (majorana (F.wave u)) (partner (F.wave u))).trans (add_le_add hm hp)
  have he : majorana (F.wave u) - partner (F.wave u) = (2 : ℝ) • F.wave u := by
    rw [majorana, partner, two_smul]
    abel
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

theorem wave_project (U : Modes H) (u : I → ℝ) :
    (F.rotate U).wave (U.project u) = F.wave u := by
  simp only [wave, Modes.project, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, F.inverse]

theorem c_lift (U : Modes H) (k : I) :
    (F.rotate U).c k * F.lift H - F.lift H * (F.rotate U).c k =
      U.energy k • (F.rotate U).c k := by
  rw [F.diagonalization U]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub, occupation, CAR.quadratic]
  simp [smul_ite]

/-- Exact commutator in normal coordinates. -/
theorem wave_lift (U : Modes H) (u : I → ℝ) :
    F.wave u * F.lift H - F.lift H * F.wave u =
      (F.rotate U).wave (fun a => U.project u a * U.energy a) := by
  rw [← F.wave_project U u]
  simp only [wave, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub, F.c_lift U, smul_smul]

/-- A bound on one-particle energies controls a commutator in the full
many-body algebra with no factor for the number of modes. -/
theorem wave_current (U : Modes H) (hM : 0 ≤ M) (he : ∀ a, |U.energy a| ≤ M)
    {u : I → ℝ} (hδ : 0 ≤ δ) (hu : ∑ i, u i ^ 2 ≤ δ ^ 2) :
    ‖F.wave u * F.lift H - F.lift H * F.wave u‖ ≤ M * δ := by
  rw [F.wave_lift U u]
  apply (F.rotate U).wave_bound (mul_nonneg hM hδ)
  rw [mul_pow]
  calc
    _ ≤ ∑ a, M ^ 2 * U.project u a ^ 2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [mul_pow, mul_comm, ← sq_abs (U.energy a)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (he a) _) (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, U.project_sq]
      exact mul_le_mul_of_nonneg_left hu (sq_nonneg _)

theorem c_current (U : Modes H) (hM : 0 ≤ M) (he : ∀ a, |U.energy a| ≤ M)
    (i : I) : ‖F.c i * F.lift H - F.lift H * F.c i‖ ≤ M := by
  have h : ∑ j, (Pi.single i (1 : ℝ) : I → ℝ) j ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simp [Pi.single_apply, ite_pow]
  have hc := F.wave_current U hM he zero_le_one h
  rwa [F.wave_single, one_smul, mul_one] at hc

end CAR

end Mbl.Localization
