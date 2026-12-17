import Kpz.ThermalState.BlockTrace

/-!
# Partition ratios as boundary expectations

Deleting the first bond leaves a single free site and a shorter
chain. The normalized trace ratio is the expectation of the relative
Gibbs weight for this deletion. This observable and its inverse are
uniformly bounded, and it admits an approximation on a fixed prefix.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (β : ℝ)

theorem raw_left (n : ℕ) : raw η β n 0 ∅ = 1 := by
  have hz : bonds n 0 ∅ = ∅ := by ext i; simp
  rw [raw, hz, bondEnergy, sum_empty]
  simp [weight]

theorem Z_one : Z η β 1 = 1 := by
  apply Complex.ofReal_injective
  rw [coe_Z η β 0, ← raw_full, raw_left, ntr_one, Complex.ofReal_one]

theorem ntr_full (n : ℕ) : ntr (raw η β n n ∅) = Z η β (n+1) := by
  rw [raw_full, coe_Z]

theorem ntr_deleted (n : ℕ) (hn : 0 < n) : ntr (raw η β n n {0}) = Z η β n := by
  have h : raw η β n n {0} = tailWeight η β n 0 := by
    simpa only [insert_empty_eq, raw_left, Matrix.one_mul, tailWeight] using
      raw_end η β n (empty_subset _) hn
  rw [h, tail_mass η β hn, Nat.sub_zero]

variable {k : ℕ}

theorem ratio_raw (S T : Finset (Fin n)) :
    gibbs (bondEnergy η S) β (correction η T S β) =
      ntr (weight (bondEnergy η T) β) / ntr (weight (bondEnergy η S) β) := by
  rw [gibbs_ntr (bondEnergy_herm _ _), correction, ← Matrix.mul_assoc, ntr_mul_comm,
    ← Matrix.mul_assoc, weight_neg_mul, Matrix.one_mul]

theorem ratio_prefix (hk : 0 < k) (hkn : k ≤ n) :
    gibbs (bondEnergy η (bonds n k ∅)) β (removal η β n 0 k) =
      ((Z η β k / Z η β (k+1):ℝ):ℂ) := by
  change gibbs _ _ (correction η (bonds n k {0}) (bonds n k ∅) β) = _
  rw [ratio_raw]
  change ntr (raw η β n k {0}) / ntr (raw η β n k ∅) = _
  rw [← pad_prefix η β n hkn, ← pad_prefix η β n hkn ∅,
    ntr_pad (by omega), ntr_pad (by omega), ntr_full, ntr_deleted η β k hk, Complex.ofReal_div]

theorem deleted_bound (k : ℕ) (hn : 0 < n) :
    ‖removal η β n 0 k‖ ≤ correctionBound η β := by
  let i : Fin n := ⟨0,hn⟩
  have h := correction_norm η i ((bonds n k ∅).erase i) (bonds n k ∅) β
    (fun x hx => (erase_agrees _ i x hx).symm)
  rw [← bonds_erase] at h
  exact h

theorem ratio_upper (k : ℕ) : Z η β k / Z η β (k+1) ≤ correctionBound η β := by
  by_cases h : k = 0
  · rw [h, Z_zero, Z_one, div_one]
    exact one_le_correctionBound _ _
  have hk := Nat.pos_of_ne_zero h
  have hb := (norm_gibbs_le _ (removal η β k 0 k) β
    (bondEnergy_herm η (bonds k k ∅))).trans (deleted_bound η β k hk)
  rwa [ratio_prefix η β hk le_rfl, Complex.norm_real, Real.norm_of_nonneg
    (div_nonneg (Z_pos _ _ _).le (Z_pos _ _ _).le)] at hb

theorem ratio_lower (k : ℕ) : (correctionBound η β)⁻¹ ≤ Z η β k / Z η β (k+1) := by
  by_cases h : k = 0
  · rw [h, Z_zero, Z_one, div_one]
    exact inv_le_one_of_one_le₀ (one_le_correctionBound _ _)
  have hk := Nat.pos_of_ne_zero h
  let i : Fin k := ⟨0,hk⟩
  have hc := correction_norm η i (bonds k k ∅) ((bonds k k ∅).erase i) β
    (erase_agrees _ i)
  rw [← bonds_erase] at hc
  have hb := (norm_gibbs_le _ _ β (bondEnergy_herm η (bonds k k {0}))).trans hc
  rw [ratio_raw] at hb
  change ‖ntr (raw η β k k ∅) / ntr (raw η β k k {0})‖ ≤ correctionBound η β at hb
  rw [ntr_full, ntr_deleted η β k hk, ← Complex.ofReal_div, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (Z_pos _ _ _).le (Z_pos _ _ _).le)] at hb
  rw [← inv_div]
  simpa only [one_div] using one_div_le_one_div_of_le (div_pos (Z_pos _ _ _) (Z_pos _ _ _)) hb

/-- A local approximation of the relative weight for the first bond. -/
def boundaryRatio (n t : ℕ) (hn : 0 < n) :=
  localCorrection η (bonds n n {0}) (bonds n n ∅) β ⟨0,hn⟩ t

theorem boundaryRatio_before (t : ℕ) (hn : 0 < n) :
    Before (t+2) (boundaryRatio η β n t hn) :=
  (localCorrection_before η ⟨0,hn⟩ _ _ _ _).weaken (by simp only [Fin.val_succ]; omega)

theorem boundaryRatio_norm (t : ℕ) (hn : 0 < n) :
    ‖boundaryRatio η β n t hn‖ ≤ correctionBound η β := by
  let i : Fin n := ⟨0,hn⟩
  have h := localCorrection_norm η i ((bonds n n ∅).erase i) (bonds n n ∅) β
    (fun x hx => (erase_agrees _ i x hx).symm) t
  rw [← bonds_erase] at h
  exact h

theorem boundaryRatio_error {t : ℕ} (ht : t < k) (hkn : k ≤ n) :
    ‖boundaryRatio η β n t (by omega) - removal η β n 0 k‖ ≤
      localityFactor η β * (1/2)^t := by
  let i : Fin n := ⟨0,by omega⟩
  have he (S : Finset ℕ) : restricted η i.succ (bonds n k S) t =
      restricted η i.succ (bonds n n S) t := by
    unfold restricted
    congr 1
    ext x
    rw [mem_inter, mem_inter, mem_bonds, mem_bonds]
    by_cases hx : x ∈ ballBonds i.succ t
    · have hh := mem_ballBonds.mp hx
      simp only [i, Fin.val_succ] at hh
      simp only [show x.val < n by omega, show x.val < k by omega]
    · simp only [hx, and_false]
  have h := localCorrection_sub η i ((bonds n k ∅).erase i) (bonds n k ∅) β
    (fun x hx => (erase_agrees _ i x hx).symm) (r := t) (by omega)
  rw [← bonds_erase, localCorrection, he, he] at h
  exact h

end Kpz.ThermalState.Block
