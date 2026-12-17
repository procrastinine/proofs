import Kpz.ThermalState.Layers
import Kpz.ThermalState.Geometry
import Kpz.Experiment.CountingComplex

/-!
# Imaginary-time evolution of a local spin

For an open nearest-neighbour chain we prove explicit operator norm
bounds for evolution through a finite imaginary time and for truncating
its Hamiltonian to a neighbourhood of the spin. No symmetry or
clustering hypothesis is required.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ} [NeZero d]

/-- Bonds with both sites at distance at most `r` from `i`. -/
def ballBonds (i : Fin (n+1)) (r : ℕ) :=
  univ.filter fun j : Fin n => i.val ≤ j.val + r ∧ j.val + 1 ≤ i.val + r

@[simp] theorem mem_ballBonds {i : Fin (n+1)} {r : ℕ} {j : Fin n} :
    j ∈ ballBonds i r ↔ i.val ≤ j.val + r ∧ j.val + 1 ≤ i.val + r := by
  simp [ballBonds]

/-- The new bonds after enlarging a neighbourhood by one site at each end. -/
def shell (i : Fin (n+1)) (r : ℕ) := ballBonds i (r+1) \ ballBonds i r

theorem shell_size (i : Fin (n+1)) (r : ℕ) : (shell i r).card ≤ 2 := by
  have h : (shell i r).image Fin.val ⊆ {i.val + r, i.val - (r+1)} := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have ⟨h1,h2⟩ := Finset.mem_sdiff.mp hk; rw [mem_ballBonds] at h1 h2
    simp only [mem_insert, mem_singleton]
    omega
  rw [← card_image_of_injective (shell i r) Fin.val_injective]
  exact (card_le_card h).trans card_le_two

variable (η : Bond d) (i : Fin (n+1))

/-- A truncated Hamiltonian in the original matrix algebra. -/
def nearH (r : ℕ) := bondEnergy η (ballBonds i r)

theorem nearH_zero : nearH η i 0 = 0 := by
  have hz : ballBonds i 0 = ∅ := by
    ext j
    simp only [mem_ballBonds, notMem_empty, iff_false]
    omega
  rw [nearH, hz, bondEnergy, sum_empty]

theorem nearH_full : nearH η i n = η.HZ 0 (n+1) := by
  have hf : ballBonds i n = univ := by
    ext j
    simp only [mem_ballBonds, mem_univ, iff_true]
    omega
  rw [nearH, hf, bondEnergy, HZ_bonds]

theorem nearH_step (r : ℕ) :
    nearH η i (r+1) - nearH η i r = bondEnergy η (shell i r) := by
  have h : ballBonds i r ⊆ ballBonds i (r+1) := by
    intro j hj
    simp only [mem_ballBonds] at hj ⊢
    omega
  exact (sum_sdiff_eq_sub h).symm

theorem norm_bond (b X : ℤ) (L : ℕ) : ‖η.bondF b L X‖ ≤ ‖η.h‖ := by
  unfold Bond.bondF
  split_ifs
  · exact Kpz.Experiment.norm_padL_le (by omega) _ _
  · rw [norm_zero]
    exact norm_nonneg _

theorem norm_nearH_step (r : ℕ) : ‖nearH η i (r+1) - nearH η i r‖ ≤ 2 * ‖η.h‖ := by
  rw [nearH_step, bondEnergy]
  calc
    _ ≤ ∑ _ ∈ shell i r, ‖η.h‖ := norm_sum_le_of_le _ fun _ _ => norm_bond η _ _ _
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast shell_size i r) (norm_nonneg _)

theorem nearH_away {j : Fin (n+1)} {r : ℕ} (hj : r < (offset i j).natAbs) :
    (siteMU j).Comm (nearH η i r) := by
  unfold offset at hj
  refine (siteMU j).comm_sum (ballBonds i r) fun k hk => ?_
  rw [mem_ballBonds] at hk
  exact η.comm_bondF 0 _ j (by omega) (by omega)

theorem shell_commutes {X : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ}
    (r : ℕ) (hX : ∀ j, r < (offset i j).natAbs → (siteMU j).Comm X) :
    Commute (nearH η i (r+1) - nearH η i (r+2)) X := by
  rw [← neg_sub, nearH_step]
  refine (Commute.sum_left _ _ _ fun k hk => ?_).neg_left
  have ⟨h1,h2⟩ := Finset.mem_sdiff.mp hk; rw [mem_ballBonds] at h1 h2
  refine η.bondF_comm_of (by omega) (hX _ ?_) (hX _ ?_)
  · simp only [offset]
    omega
  · simp only [offset]
    omega

/-- The full imaginary-time problem is a sequence of layers with
a cost of at most four times the one-bond norm per unit time. -/
theorem spin_layers (β : ℝ) (q : One d) :
    Layers (fun r => β • nearH η i r) (loc i q) (4 * |β| * ‖η.h‖) where
  step r := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    calc
      _ ≤ 2 * (|β| * (2 * ‖η.h‖)) := by gcongr; exact norm_nearH_step η i r
      _ = _ := by ring
  outer r := by
    rw [← smul_sub]
    refine (shell_commutes η i r (fun j hj => comm_loc_of_ne ?_ q)).smul_left β
    intro he
    subst j
    simp [offset] at hj
  inner r := by
    rw [← smul_sub]
    exact (((shell_commutes η i r fun _ hj => nearH_away η i hj).symm.smul_left β).smul_right β)

theorem imaginary_scale {ι : Type*} [Fintype ι] [DecidableEq ι] (H A : Matrix ι ι ℂ) (β : ℝ) :
    imaginary (β • H) 1 A = imaginary H β A := by
  simp only [imaginary, weight, ← smul_neg, neg_smul, one_smul]

/-- A constant depending only on the interaction strength and temperature. -/
def localityFactor (β : ℝ) :=
  Real.exp (2 * (4 * |β| * ‖η.h‖) * Real.exp (4 * |β| * ‖η.h‖))

theorem localityFactor_pos (β : ℝ) : 0 < localityFactor η β := Real.exp_pos _

/-- All finite volumes obey the same bound on the evolved single-site operator. -/
theorem norm_imaginary_loc (β : ℝ) (q : One d) :
    ‖imaginary (η.HZ 0 (n+1)) β (loc i q)‖ ≤ 2 * (‖q‖ * localityFactor η β) := by
  have h := (spin_layers η i β q).bounded n
  rw [nearH_full, nearH_zero, smul_zero, norm_zero, mul_zero, zero_add, imaginary_scale] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Kpz.Experiment.norm_loc_op_le i q) (Real.exp_pos _).le)
      (by norm_num))

/-- Truncating at radius `r` makes at most an exponentially small error. -/
theorem norm_imaginary_loc_trunc (β : ℝ) (q : One d) {r : ℕ} (hr : r ≤ n) :
    ‖imaginary (η.HZ 0 (n+1)) β (loc i q) - imaginary (nearH η i r) β (loc i q)‖ ≤
      ‖q‖ * localityFactor η β * (1/2)^r := by
  have h := (spin_layers η i β q).truncation hr
  rw [nearH_full, nearH_zero, smul_zero, norm_zero, mul_zero, zero_add, imaginary_scale,
    imaginary_scale] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Kpz.Experiment.norm_loc_op_le i q) (Real.exp_pos _).le)
      (by positivity))

end Kpz.ThermalState
