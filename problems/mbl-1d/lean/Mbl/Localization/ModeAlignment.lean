module

public import Mbl.Localization.SharpTail
public import Mbl.Localization.Comparison

/-!
# Choosing compatible signs for the localized modes

Choose each real eigenvector to be nonnegative at a reference site.
When both systems have a mode concentrated at that site, the two
chosen vectors have positive overlap on their common coordinates.
This fixes the relative sign for comparisons across volumes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset Mbl.Memory

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {H : Matrix I I ℝ} {G : Matrix J J ℝ} {i : I} {p : I → ℤ} {q : ℝ}

namespace Modes

/-- Orient a real eigenbasis at one site without changing the mode
labels or energies. -/
def align (U : Modes H) (i : I) : Modes H where
  energy := U.energy
  entry a := nearestSign (U.entry a i) • U.entry a
  eigen a := by
    rw [Matrix.mulVec_smul, U.eigen, smul_comm]
  orthogonal a b := by
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_mul_mul_comm (nearestSign (U.entry a i)) _ (nearestSign (U.entry b i)),
      ← Finset.mul_sum]
    rw [U.orthogonal]
    by_cases h : a = b
    · subst b
      simp [nearestSign_sq]
    · simp [h]
  complete j k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    have h (s x y : ℝ) : nearestSign s * x * (nearestSign s * y) = x * y := by
      rw [mul_mul_mul_comm, nearestSign_sq, one_mul]
    simp only [h, U.complete]

theorem align_abs (U : Modes H) (i a j : I) :
    |(U.align i).entry a j| = |U.entry a j| := by
  simp only [align, Pi.smul_apply, smul_eq_mul, nearestSign]
  split <;> simp

theorem align_center (U : Modes H) (i a : I) :
    (U.align i).entry a i = |U.entry a i| := by
  simp only [align, Pi.smul_apply, smul_eq_mul, nearestSign]
  split
  · next h => rw [one_mul, abs_of_nonneg h]
  · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

/-- The mode assigned to the site, with the sign fixed at its center. -/
def oriented (U : Modes H) (i : I) := (U.align i).entry (U.assignment i)

theorem oriented_unit (U : Modes H) (i : I) : ∑ j, U.oriented i j ^ 2 = 1 :=
  (U.align i).row_sum _

theorem oriented_eigen (U : Modes H) (i : I) :
    H *ᵥ U.oriented i = U.energy (U.assignment i) • U.oriented i :=
  (U.align i).eigen _

theorem oriented_abs (U : Modes H) (i j : I) :
    |U.oriented i j| = |U.entry (U.assignment i) j| := U.align_abs i _ j

theorem oriented_center (U : Modes H) (i : I) (h : U.leakage i < 1) :
    1 / 2 < U.oriented i i := by
  rw [oriented, align_center]
  exact (U.assigned i h).center h

theorem oriented_concentrated (U : Modes H) (h : U.leakage i ≤ 1 / 8) :
    Concentrated i (U.oriented i) := by
  have he := U.concentrated h
  exact ⟨U.oriented_unit i, by rw [U.oriented_abs]; exact he.center,
    by simp only [U.oriented_abs]; exact he.small⟩

end Modes

theorem GeometricAt.eighth {U : Modes H} (h : GeometricAt p i U q) (hp : Function.Injective p)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 17) : U.leakage i ≤ 1 / 8 :=
  (h.leakage hp hq (by linarith)).trans ((div_le_iff₀ (by linarith)).mpr (by linarith))

namespace Extension

/-- Both oriented modes have a positive mutual overlap even if their
domains have different sizes. -/
theorem oriented_overlap (U : Modes H) (V : Modes G) (e : I ↪ J)
    (hu : U.leakage i ≤ 1 / 8) (hv : V.leakage (e i) ≤ 1 / 8) :
    1 / 8 ≤ cross e (U.align i) (realFrame (V.align (e i))) (U.assignment i)
      (V.assignment (e i)) := by
  let u := U.oriented i
  let v := V.oriented (e i)
  have h : |∑ j ∈ Finset.univ.erase i, u j * v (e j)| ≤ 1 / 8 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (U.oriented_concentrated hu).small
    exact Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ((V.oriented_concentrated hv).amplitude _)
  have hc : 1 / 4 ≤ u i * v (e i) := by
    have hu' : 1 / 2 < u i := U.oriented_center i (by linarith)
    have hv' : 1 / 2 < v (e i) := V.oriented_center (e i) (by linarith)
    nlinarith
  change 1 / 8 ≤ ∑ j, u j * v (e j)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  linarith [(abs_le.mp h).1]

end Extension

end Mbl.Localization
