import Kpz.ThermalState.Support

/-!
# Layers of an interaction with missing bonds

All bond sets below are arbitrary, so cuts already made in the chain
are allowed. Around a given site the Hamiltonian changes by at most
two terms at each step. Every such term commutes with all observables
supported two layers farther in.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (i : Fin (n+1)) (S : Finset (Fin n))

/-- The bonds present in the chain and in the specified neighbourhood. -/
def restricted (r : ℕ) := bondEnergy η (S ∩ ballBonds i r)

theorem bondEnergy_herm : (bondEnergy η S)ᴴ = bondEnergy η S := by
  simp only [bondEnergy, conjTranspose_sum, Bond.bondF_conjTranspose]

theorem bondEnergy_nonlocal {j : Fin (n+1)}
    (h : ∀ k ∈ S, j.val ≠ k.val ∧ j.val ≠ k.val + 1) :
    (siteMU j).Comm (bondEnergy η S) := by
  refine (siteMU j).comm_sum S fun k hk => ?_
  have he := h k hk
  exact η.comm_bondF 0 k.val j (by omega) (by omega)

theorem bondEnergy_norm : ‖bondEnergy η S‖ ≤ (S.card:ℝ) * ‖η.h‖ := by
  unfold bondEnergy
  refine (norm_sum_le_of_le _ (fun _ _ => norm_bond η _ _ _)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

theorem restricted_zero : restricted η i S 0 = 0 := by
  have hz : ballBonds i 0 = ∅ := by
    ext j
    simp only [mem_ballBonds, notMem_empty, iff_false]
    omega
  rw [restricted, hz, inter_empty, bondEnergy, sum_empty]

theorem restricted_full : restricted η i S n = bondEnergy η S := by
  have hf : ballBonds i n = univ := by
    ext j
    simp only [mem_ballBonds, mem_univ, iff_true]
    omega
  rw [restricted, hf, inter_univ]

theorem restricted_step (r : ℕ) :
    restricted η i S r - restricted η i S (r+1) = -bondEnergy η (S ∩ shell i r) := by
  have h : S ∩ ballBonds i r ⊆ S ∩ ballBonds i (r+1) := by
    intro j hj
    simp only [mem_inter, mem_ballBonds] at hj ⊢
    exact ⟨hj.1, by omega⟩
  have he : (S ∩ ballBonds i (r+1)) \ (S ∩ ballBonds i r) = S ∩ shell i r := by
    ext j
    simp only [shell, Finset.mem_sdiff, mem_inter]
    tauto
  rw [← neg_sub, restricted, restricted, bondEnergy, bondEnergy,
    ← Finset.sum_sdiff_eq_sub h, he, bondEnergy]

theorem restricted_step_norm (r : ℕ) :
    ‖restricted η i S r - restricted η i S (r+1)‖ ≤ 2 * ‖η.h‖ := by
  have he := (card_le_card (show S ∩ shell i r ⊆ shell i r from inter_subset_right)).trans (shell_size i r)
  rw [restricted_step, norm_neg]
  exact (bondEnergy_norm η _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast he) (norm_nonneg _))

theorem restricted_away {j : Fin (n+1)} {r : ℕ} (hjr : r < (offset i j).natAbs) :
    (siteMU j).Comm (restricted η i S r) := by
  unfold offset at hjr
  apply bondEnergy_nonlocal
  intro k hk
  have hx := mem_ballBonds.mp (mem_inter.mp hk).2
  omega

theorem restricted_before (r : ℕ) : Before (i.val+r+1) (restricted η i S r) := by
  intro j hj
  exact restricted_away η i S (by unfold offset; omega)

theorem restricted_after (r : ℕ) : After (i.val-r) (restricted η i S r) := by
  intro j hj
  exact restricted_away η i S (by unfold offset; omega)

theorem restricted_comm (r : ℕ) :
    Commute (restricted η i S r) (restricted η i S (r+1) - restricted η i S (r+2)) := by
  rw [restricted_step]
  symm
  refine (Commute.sum_left _ _ _ fun k hk => ?_).neg_left
  have ⟨h1,h2⟩ := Finset.mem_sdiff.mp (mem_inter.mp hk).2
  rw [mem_ballBonds] at h1 h2
  refine η.bondF_comm_of (by omega) (restricted_away η i S ?_) (restricted_away η i S ?_)
  · simp only [offset]
    omega
  · simp only [offset]
    omega

/-- After the first step, a change on the bond immediately to the
left of the centre no longer affects the newly introduced layer. -/
theorem restricted_step_agree (j : Fin n) (T : Finset (Fin n))
    (he : ∀ k, k ≠ j → (k ∈ S ↔ k ∈ T)) (r : ℕ) :
    restricted η j.succ S (r+1) - restricted η j.succ S (r+2) =
    restricted η j.succ T (r+1) - restricted η j.succ T (r+2) := by
  rw [restricted_step, restricted_step]
  suffices h : S ∩ shell j.succ (r+1) = T ∩ shell j.succ (r+1) by rw [h]
  ext k
  rw [mem_inter, mem_inter]
  by_cases hk : k = j
  · subst k
    have h : j ∉ shell j.succ (r+1) := fun ht =>
      (Finset.mem_sdiff.mp ht).2 (mem_ballBonds.mpr (by simp only [Fin.val_succ]; omega))
    simp only [h, and_false]
  · rw [he k hk]

end Kpz.ThermalState
