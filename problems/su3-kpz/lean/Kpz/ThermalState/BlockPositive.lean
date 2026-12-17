import Kpz.ThermalState.BlockCut
import Kpz.ThermalState.BlockPath

/-!
# Strictly positive interval weights

The replacement of one bond by a cut is uniformly bounded. Extending
the chain by one site changes the replacement only by an amount
exponentially small in its distance to the new site. The resulting
triangular recursion guarantees invertibility along the whole path
from zero cut weight to a fixed positive value.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {j k l : ℕ}

theorem bonds_erase (i : Fin n) (k : ℕ) : bonds n k {i.val} = (bonds n k ∅).erase i := by
  ext x
  simp only [mem_bonds, mem_erase, mem_singleton, notMem_empty, not_false_eq_true, true_and,
    ne_eq, Fin.ext_iff, and_comm]

variable (η : Bond d) (β : ℝ) (n : ℕ)

/-- An upper bound for the replacement and its one-site increments,
with the decay factor removed. -/
def control := 4 * localityFactor η β

theorem control_pos : 0 < control η β :=
  mul_pos (by norm_num) (localityFactor_pos _ _)

/-- A single strictly positive cut weight works for every volume. -/
def activity := (1/12) / control η β

theorem activity_pos : 0 < activity η β :=
  div_pos (by norm_num) (control_pos _ _)

theorem removal_bound (hk : k < n) : ‖removal η β n k (k+1)‖ ≤ control η β := by
  let i : Fin n := ⟨k,hk⟩
  have h := correction_norm η i ((bonds n (k+1) ∅).erase i) (bonds n (k+1) ∅) β
    (fun j hj => (erase_agrees _ i j hj).symm)
  rw [← bonds_erase] at h
  exact h.trans (by unfold control; linarith [localityFactor_pos η β])

theorem removal_near (hk : k < n) (hj : j < k) (hl : k ≤ l) :
    ‖removal η β n j l -
      localCorrection η (bonds n k {j}) (bonds n k ∅) β ⟨j,by omega⟩ (k-j-1)‖ ≤
      localityFactor η β * (1/2)^(k-j-1) := by
  let i : Fin n := ⟨j, by omega⟩
  have he (S : Finset ℕ) : restricted η i.succ (bonds n l S) (k-j-1) =
      restricted η i.succ (bonds n k S) (k-j-1) := by
    unfold restricted
    congr 1
    ext x
    rw [mem_inter, mem_inter, mem_bonds, mem_bonds]
    by_cases hx : x ∈ ballBonds i.succ (k-j-1)
    · have ht := mem_ballBonds.mp hx
      simp only [i, Fin.val_succ] at ht
      simp only [show x.val < l by omega, show x.val < k by omega]
    · simp only [hx, and_false]
  have h := localCorrection_sub η i ((bonds n l ∅).erase i) (bonds n l ∅) β
    (fun x hx => (erase_agrees _ i x hx).symm) (r := k-j-1) (by omega)
  rw [← bonds_erase, norm_sub_rev, localCorrection, he, he] at h
  exact h

theorem removal_step (hk : k < n) (hj : j < k) :
    ‖removal η β n j (k+1)-removal η β n j k‖ ≤ control η β * (1/2)^(k-j) := by
  have h₁ := removal_near η β n hk hj (Nat.le_succ _)
  have h₂ := removal_near η β n hk hj le_rfl
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [control, show k-j = k-j-1+1 by omega, Nat.add_sub_cancel, pow_succ]
  ring

theorem recursion {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) :
    Recursion n (quotient η β n p) (removal η β n) p (control η β) where
  initial := by rw [quotient_equation, range_zero, sum_empty, smul_zero, sub_zero]
  equation k _ := quotient_equation _ _ _ _ _
  edge _ h := removal_bound _ _ _ h
  step _ h _ h' := removal_step _ _ _ h h'
  nonneg := hp.1
  small := (le_div_iff₀ (control_pos η β)).mp hp.2

theorem density_continuous (k : ℕ) : Continuous (fun t => density η β n t k) := by
  unfold density signedSum
  fun_prop

theorem density_herm (k : ℕ) (p : ℝ) : (density η β n p k)ᴴ = density η β n p k := by
  simp only [density, signedSum, conjTranspose_sum, conjTranspose_smul, star_trivial, raw_herm]

theorem density_zero (k : ℕ) : density η β n 0 k = raw η β n k ∅ := by
  rw [density, signedSum, sum_eq_single ∅]
  · simp
  · intro s _ hs
    rw [neg_zero, zero_pow (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs)), zero_smul]
  · simp

theorem density_unit {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) (hk : k ≤ n) :
    IsUnit (density η β n p k) := by
  have h := (recursion η β n hp).isUnit hk
  apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
  intro V W he
  change V * density η β n p k = W * density η β n p k at he
  apply h.mul_left_inj.mp
  rw [quotient, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]

/-- Positivity is uniform in the prefix length and in the ambient chain. -/
theorem density_positive {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (activity η β)) (hk : k ≤ n) :
    IsStrictlyPositive (density η β n p k) := by
  apply positive_path hp.1 (fun t => density η β n t k) (density_continuous _ _ _ _)
    (density_herm _ _ _ _) (fun _ ht => density_unit _ _ _ ⟨ht.1, ht.2.trans hp.2⟩ hk)
  rw [density_zero]
  exact weight_nonneg (bondEnergy_herm _ _) _

/-- The signed interval matrix on `n+1` sites is positive definite. -/
theorem positive : (density η β n (activity η β) n).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    (density_positive η β n ⟨(activity_pos η β).le,le_rfl⟩ le_rfl)

end Kpz.ThermalState.Block
