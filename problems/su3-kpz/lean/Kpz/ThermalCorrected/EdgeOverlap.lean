import Kpz.ThermalCorrected.EdgeResponse

/-!
# From the current overlap to the first-site susceptibility

The time evolution may differ from the operator in the Gibbs weight,
provided the two commute. Integration by parts leaves a sum of spin
pairings with the ends. All discarded pairs span the central cut, so
their total contribution decays exponentially in the distance to the
nearer end.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic
namespace Kpz.ThermalState

variable {d n : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d}

theorem current_moment {α : Type*} [Fintype α] [DecidableEq α]
    {H D : Matrix α α ℂ} (hc : Commute H D) (Q Z : Matrix α α ℂ) (β : ℝ) :
    gibbs H β (current D Q * Z) = gibbs H β (Q * spinDeriv D Z) := by
  have h := gibbs_spinDeriv H D (Q * Z) β hc
  rw [spinDeriv_mul, gibbs_add] at h
  rw [current, Matrix.neg_mul, gibbs_neg, eq_neg_of_add_eq_zero_left h, neg_neg]

def edgeLoss (η : Bond d) (β : ℝ) (q : One d) (k : Fin (n+1)) :=
  (∑ i ∈ Iio k, gibbs (η.HZ 0 (n+1)) β (loc i q * loc (Fin.last n) q)) +
    ∑ i ∈ (Iio k)ᶜ, gibbs (η.HZ 0 (n+1)) β (loc i q * loc 0 q)

theorem edgeLoss_value (η : Bond d) (β : ℝ) (q : One d) (k : Fin (n+1)) :
    gibbs (η.HZ 0 (n+1)) β (left k q * (loc 0 q - loc (Fin.last n) q)) =
      edgeProbe η β q n - edgeLoss η β q k := by
  rw [left, Matrix.mul_sub, Finset.sum_mul, Finset.sum_mul, gibbs_sub, gibbs_sum, gibbs_sum,
    edgeProbe, edgeMatrix, gibbs_sum, ← sum_add_sum_compl (Iio k), edgeLoss]
  simp only [edgePair, pair_comm q 0]
  abel

theorem edgeLoss_bound (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) {k : Fin (n+1)} {r : ℕ} (hl : r ≤ k.val) (hr : r+k.val ≤ n+1) :
    ‖edgeLoss η β q k‖ ≤ (n+1:ℝ) * (B.q * (B.coeff * ‖q‖^2) * B.rho^r) := by
  let D := B.q * (B.coeff * ‖q‖^2) * B.rho^r
  have hd : 0 ≤ B.q * (B.coeff * ‖q‖^2) := by
    have h := B.qpos
    have h' := B.coeff_pos
    positivity
  have h {i j : Fin (n+1)} (hs : r ≤ (offset i j).natAbs) :
      ‖gibbs (η.HZ 0 (n+1)) β (loc i q * loc j q)‖ ≤ D :=
    (pair_finite B hm hz i j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one B.rho_pos.le B.rho_lt.le hs) hd)
  unfold edgeLoss
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum fun i hi => h (by
      have hw := mem_Iio.mp hi
      simp only [offset, Fin.val_last]
      omega)))
    ((norm_sum_le _ _).trans (sum_le_sum fun i hi => h (by
      have hw := mem_compl.mp hi
      rw [mem_Iio] at hw
      simp only [offset, Fin.val_zero]
      omega)))).trans ?_)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul,
    ← Nat.cast_add, Finset.card_add_card_compl, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

variable {κ : ℝ} {H Z : Obs d (n+1)}

theorem end_overlap (β : ℝ) (hc : Commute (η.HZ 0 (n+1)) H)
    (he : spinDeriv H Z = (κ:ℂ) • (loc 0 q - loc (Fin.last n) q)) (k : Fin (n+1)) :
    gibbs (η.HZ 0 (n+1)) β (current H (left k q) * Z) =
      (κ:ℂ) * (edgeProbe η β q n - edgeLoss η β q k) := by
  rw [current_moment hc, he, Matrix.mul_smul, gibbs_smul, edgeLoss_value]

/-- In the interval from `-m` to `m`, this cut is immediately after
site zero whenever the interval has more than one site. -/
def centralCut (m : ℕ) : Fin (2*m+1) := ⟨min (m+1) (2*m), by omega⟩

theorem edgeLoss_tendsto (hz : ZeroSpin η β q) :
    Tendsto (fun m => edgeLoss η β q (centralCut m)) atTop (𝓝 0) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  let D := B.q * (B.coeff * ‖q‖^2)
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 B.rho_pos.le B.rho_lt
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one B.rho_pos.le B.rho_lt
  apply squeeze_zero_norm
    (fun n => edgeLoss_bound B le_rfl hz (k:=centralCut n) (r:=n)
      (by simp [centralCut]; omega) (by simp [centralCut]; omega))
  convert (((h₁.const_mul 2).add h₂).mul_const D) using 1
  · ext m
    simp only [Nat.cast_mul, Nat.cast_ofNat, D, pow_one]
    ring
  · ring_nf

/-- The endpoint identity identifies the full complex thermodynamic
current overlap. Here the Hamiltonian `D` can include arbitrary extra
terms conserved by the Gibbs exponent. -/
theorem corrected_overlap (hq : qᴴ = q) (hz : ZeroSpin η β q)
    (D Y : ∀ n, Obs d (n+1))
    (hc : ∀ᶠ n in atTop, Commute (η.HZ 0 (n+1)) (D n))
    (he : ∀ᶠ n in atTop, spinDeriv (D n) (Y n) =
      (κ:ℂ) • (loc 0 q - loc (Fin.last n) q)) :
    Tendsto (fun m => gibbs (η.HZ 0 (2*m+1)) β
      (current (D (2*m)) (left (centralCut m) q) * Y (2*m)))
      atTop (𝓝 ((κ:ℂ) * edgeResponse η β q)) := by
  have ht : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (f:=id) (by intro m; dsimp; omega) tendsto_id
  have hu := (((edgeResponse_complex_limit hq hz).comp ht).sub
    (edgeLoss_tendsto hz)).const_mul (κ:ℂ)
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [ht.eventually hc,ht.eventually he] with m h₁ h₂
  exact (end_overlap β h₁ h₂ (centralCut m)).symm


end Kpz.ThermalState
