module

public import Mbl.Jacobi.PoleGap

/-!
# Recovery of moments at individual poles

A row of repeated diagonal derivatives gives products of a selected
pole with powers of a spectral average. A two-term recursion separates
the selected pole without dividing by any eigenvector coordinate.
-/

@[expose] public section
noncomputable section

open Finset

namespace Mbl.Jacobi.Poles

variable {I R : Type*} [Fintype I] [CommRing R] [Algebra ℝ R] {e d : I → ℝ}
    (P : Poles e d R) (u : I → ℝ) (Y : R)

local notation "ι" => algebraMap ℝ R

/-- Diagonal resolvent associated with the masses at one site. -/
def diagonal : R := P.transform (fun i => u i ^ 2)

/-- The power m+1 of a single pole and k powers of the diagonal resolvent. -/
def pure (m k : ℕ) (i : I) :=
  u i ^ (2*m+1) * P.L (Y * P.diagonal u ^ k * P.g i ^ (m+1))

/-- One additional pole contributes a mass factor. -/
def mixed (m k : ℕ) (i j : I) :=
  u i ^ (2*m+1) * u j ^ 2 * P.L (Y * P.diagonal u ^ k * P.g i ^ (m+1) * P.g j)

lemma mixed_diag (m k : ℕ) (i : I) : P.mixed u Y m k i i = P.pure u Y (m+1) k i := by
  rw [mixed, pure, mul_assoc _ (P.g i ^ _), ← pow_succ, ← pow_add,
    show 2*m+1+2 = 2*(m+1)+1 by omega]

lemma mixed_initial (k : ℕ) (i j : I) :
    (e i - e j) * P.mixed u Y 0 k i j =
      u j ^ 2 * P.pure u Y 0 k i - (u i * u j) * P.pure u Y 0 k j := by
  simp only [mixed, pure, Nat.mul_zero, Nat.zero_add, pow_one]
  rw [mul_left_comm, P.split_with]
  ring

lemma mixed_step (m k : ℕ) (i j : I) :
    (e i - e j) * P.mixed u Y (m+1) k i j =
      u j ^ 2 * P.pure u Y (m+1) k i - u i ^ 2 * P.mixed u Y m k i j := by
  have hh := P.split_with i j (Y * P.diagonal u ^ k * P.g i ^ (m+1))
  rw [mul_assoc _ (P.g i ^ _), ← pow_succ] at hh
  rw [mixed, mul_left_comm, hh, pure, mixed,
    show 2*(m+1)+1 = 2*m+1+2 by omega, pow_add]
  ring

lemma pure_step [DecidableEq I] (m k : ℕ) (i : I) :
    P.pure u Y (m+1) k i = P.pure u Y m (k+1) i - ∑ j ∈ univ.erase i, P.mixed u Y m k i j := by
  rw [eq_sub_iff_add_eq, ← P.mixed_diag, add_sum_erase _ _ (mem_univ i)]
  have he : Y * P.diagonal u ^ (k+1) * P.g i ^ (m+1) =
      ∑ j, ι (u j ^ 2) * (Y * P.diagonal u ^ k * P.g i ^ (m+1) * P.g j) := by
    rw [pow_succ, ← mul_assoc, mul_right_comm, diagonal, transform, Finset.mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [pure, he, map_sum, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by rw [P.scalar, mixed, mul_assoc]

/-- A per-order cost independent of any inverse amplitudes. -/
def step (n : ℕ) (H : ℝ) := 1 + (n + 1) * (2 * H)

variable {H b : ℝ}

lemma step_ge_one (n : ℕ) (hH : 0 ≤ H) : 1 ≤ step n H := le_add_of_nonneg_right (by positivity)

lemma step_ge_gap (n : ℕ) (hH : 0 ≤ H) : 2*H ≤ step n H :=
  le_add_of_nonneg_of_le zero_le_one
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))

omit [Fintype I] in
private lemma paired {a c z x y : ℝ} {i j : I} (h : PoleGap e H) (hij : i ≠ j)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) (hx : |x| ≤ b) (hy : |y| ≤ b)
    (he : (e i - e j) * z = a*x - c*y) :
    |z| ≤ 2*H*b := by
  rw [mul_right_comm, mul_comm _ H, two_mul]
  refine h.remove hij ?_
  rw [he]
  refine (abs_sub ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hx
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hy


variable {u : I → ℝ} {q : ℕ}

private lemma recover_induction (h : PoleGap e H) (hu : ∀ i, |u i| ≤ 1) (hb : 0 ≤ b)
    (hp : ∀ k < q, ∀ i, |P.pure u Y 0 k i| ≤ b) (m k : ℕ) (hm : m+k < q) :
    (∀ i, |P.pure u Y m k i| ≤ step (Fintype.card I) H ^ m * b) ∧
    (∀ i j, i ≠ j → |P.mixed u Y m k i j| ≤
        2*H * (step (Fintype.card I) H ^ m * b)) := by
  classical
  have hu' (i : I) : |u i ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hu i)
  induction m generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    have hh := hp k (by omega)
    refine ⟨hh, fun i j hij => paired h hij (hu' j) ?_ (hh i) (hh j) (P.mixed_initial u Y k i j)⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu i)).trans (hu j)
  | succ m ih =>
    let D := step (Fintype.card I) H
    have hH := h.nonneg
    have hD : 0 ≤ D := zero_le_one.trans (step_ge_one _ hH)
    have hb' : 0 ≤ D ^ m * b := by positivity
    have hmix := (ih k (by omega)).2
    have hpure (i : I) : |P.pure u Y (m+1) k i| ≤ D ^ (m+1) * b := by
      rw [P.pure_step]
      refine (abs_sub ..).trans ((add_le_add (ih (k+1) (by omega) |>.1 i)
        ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun j hj =>
          hmix i j (mem_erase.mp hj).1.symm))).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      have hn : ((univ.erase i).card : ℝ) ≤ (Fintype.card I : ℝ) + 1 :=
        le_add_of_le_of_nonneg (Nat.cast_le.mpr (card_le_univ _)) zero_le_one
      rw [pow_succ', mul_assoc D]
      change D ^ m * b + _ ≤ (1 + ((Fintype.card I : ℝ) + 1) * (2*H)) * (D^m*b)
      rw [add_mul, one_mul, mul_assoc ((Fintype.card I : ℝ) + 1)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn
        (mul_nonneg (mul_nonneg (by norm_num) hH) hb'))
    refine ⟨hpure, fun i j hij => paired h hij (hu' j) (hu' i) (hpure i)
      ((hmix i j hij).trans ?_) (P.mixed_step u Y m k i j)⟩
    rw [pow_succ', mul_assoc D]
    exact mul_le_mul_of_nonneg_right (step_ge_gap _ hH) hb'

/-- Convert weighted row estimates into all the required individual
pole moments. The result is uniform even as some amplitudes vanish. -/
theorem recover (h : PoleGap e H) (hu : ∀ i, |u i| ≤ 1) (hb : 0 ≤ b)
    (hp : ∀ k < q, ∀ i, |u i * P.L (Y * P.diagonal u ^ k * P.g i)| ≤ b)
    (i : I) (m : ℕ) (hm : m < q) :
    |u i| ^ (2*m+1) * |P.L (P.g i ^ (m+1) * Y)| ≤ step (Fintype.card I) H ^ q * b := by
  have hh : ∀ k < q, ∀ i, |P.pure u Y 0 k i| ≤ b := by simpa [pure] using hp
  have hp' := (P.recover_induction Y h hu hb hh m 0 (by omega)).1 i
  rw [pure, pow_zero, mul_one, mul_comm Y, abs_mul, abs_pow] at hp'
  exact hp'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (step_ge_one _ h.nonneg) hm.le) hb)

/-- A row test controls the regular coefficient moments from the
polynomial argument. -/
theorem moment_bound (h : PoleGap e H) {f : I → ℝ} (hu : ∀ i, |u i| ≤ 1)
    (hb : 0 ≤ b) {t : ℝ}
    (hp : ∀ k < q, ∀ i, |u i * P.L (P.transform f ^ 2 * P.diagonal u ^ k * P.g i)| ≤ b)
    (ht : step (Fintype.card I) H ^ q * b ≤ t ^ (2*q)) :
    Hermite.MomentBound e d (fun i => f i ^ 2) (slopes e f) u q t := by
  intro i k hk
  have hh := P.recover (P.transform f ^ 2) h hu hb hp i k hk
  rw [P.moment_eq h.simple, abs_neg] at hh
  exact hh.trans ht

end Mbl.Jacobi.Poles
