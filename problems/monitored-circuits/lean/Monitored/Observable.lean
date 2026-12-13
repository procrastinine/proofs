module

public import Monitored.Adaptive

/-!
# Localizable entanglement controls the trace distance

The unnormalized difference between the selected density matrix and
the predicted fraction of the average has trace norm bounded by twice
the square root of that fraction times achievable mean entanglement.
No divisions by branch weights are needed.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix

namespace Monitored.Local

variable {I R : Type} [Fintype I] [LinearOrder I] {B : Type*} [Fintype B] [LinearOrder B]

omit [LinearOrder B] in
theorem Protocol.linear (P : Protocol I R) (f : B → R → ℂ) (a : B → ℂ) (r : R) :
    P.run (fun s => ∑ b, a b * f b s) r = ∑ b, a b * P.run (f b) r := by
  induction P with
  | stop => rfl
  | @step S fs U next ih =>
    obtain ⟨i,s⟩ := r
    simp only [Protocol.run, Finset.sum_mul, mul_assoc]
    conv_lhs => enter [2,t]; rw [sum_comm]
    simp only [← Finset.mul_sum]
    exact ih i (fun b t => ∑ l, f b (l,t) * U.val l i) s

omit [Fintype I] [LinearOrder I] in
theorem rotate_col (V : Matrix.unitaryGroup B ℂ) (A : Matrix B I ℂ) (j : I) :
    colMass (V.val * A) j = colMass A j := by
  apply Complex.ofReal_injective
  rw [colMass_eq, colMass_eq, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ V.valᴴ,
    show V.valᴴ * V.val = 1 from V.prop.1, Matrix.mul_one]

omit [LinearOrder I] in
theorem rotate_all (V : Matrix.unitaryGroup B ℂ) (A : Matrix B I ℂ) :
    mass (V.val * A) = mass A :=
  sum_congr rfl fun j _ => rotate_col V A j

variable [Fintype R]

theorem localized_invariant (V : Matrix.unitaryGroup B ℂ) (M : R → Matrix B I ℂ)
    (P : Protocol I R) : localized P (fun r => V.val * M r) = localized P M := by
  refine sum_congr rfl fun r _ => congrArg Real.sqrt ?_
  have h : P.measure (fun r => V.val * M r) r = V.val * P.measure M r := by
    ext b j
    exact P.linear (fun b s => M s b j) (fun c => V.val b c) r
  rw [h]
  let A := P.measure M r
  have hg := wedge_mass_identity (V.val * A)
  rw [rotate_all, conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ V.valᴴ,
    show V.valᴴ * V.val = 1 from V.prop.1, Matrix.mul_one] at hg
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (hg.trans (wedge_mass_identity A).symm)

def columnState (M : R → Matrix B I ℂ) (j : I) : Matrix B B ℂ :=
  let A := Matrix.of fun b r => M r b j
  A * Aᴴ

def residual (M : R → Matrix B I ℂ) (j : I) (p : ℝ) :=
  columnState M j - p • ∑ k, columnState M k

omit [LinearOrder I] [Fintype B] [LinearOrder B] in
theorem residual_hermitian (M : R → Matrix B I ℂ) (j : I) (p : ℝ) :
    (residual M j p).IsHermitian := by
  have hc (k : I) : (columnState M k).IsHermitian := isHermitian_mul_conjTranspose_self _
  refine (hc j).sub (Matrix.IsHermitian.smul ?_ (show IsSelfAdjoint p from rfl))
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact sum_congr rfl fun k _ => hc k

omit [Fintype I] [LinearOrder I] in
theorem rotate_state (V : Matrix.unitaryGroup B ℂ) (M : R → Matrix B I ℂ) (j : I) :
    V.val * columnState M j * V.valᴴ = columnState (fun r => V.val * M r) j := by
  let A := Matrix.of fun b r => M r b j
  change V.val * (A * Aᴴ) * V.valᴴ = (V.val * A) * (V.val * A)ᴴ
  rw [conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype I] [LinearOrder I] [Fintype B] [LinearOrder B] in
theorem diagonal_weight (M : R → Matrix B I ℂ) (j : I) (S : Finset B) :
    ∑ b ∈ S, (columnState M j) b b = ↑(∑ r, selected (M r) S j) := by
  simp only [columnState, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    selected, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

omit [LinearOrder I] in
theorem rotated_difference (M : R → Matrix B I ℂ) (j : I) (p : ℝ) (S : Finset B)
    (V : Matrix.unitaryGroup B ℂ) :
    ∑ b ∈ S, (V.val * residual M j p * V.valᴴ) b b =
      ↑((∑ r, selected (V.val * M r) S j) - p * ∑ k, ∑ r, selected (V.val * M r) S k) := by
  simp only [residual, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul, rotate_state]
  simp only [Matrix.sub_apply, Matrix.smul_apply,
    Complex.real_smul, Matrix.sum_apply, sum_sub_distrib, ← Finset.mul_sum, diagonal_weight,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum]
  rw [sum_comm (s := S)]
  simp only [diagonal_weight, Complex.ofReal_sum]

theorem spectral_subset {H : Matrix B B ℂ} (h : H.IsHermitian) (S : Finset B) :
    let V := star h.eigenvectorUnitary
    ∑ b ∈ S, (V.val * H * V.valᴴ) b b = ↑(∑ b ∈ S, h.eigenvalues b) := by
  let U := h.eigenvectorUnitary
  change ∑ b ∈ S, (U.valᴴ * H * U.valᴴᴴ) b b = _
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at he
  simp only [conjTranspose_conjTranspose, U, he, Matrix.diagonal_apply_eq, Function.comp_apply,
    Complex.ofReal_sum]
  rfl

theorem signed_bound (f : B → ℝ) {c : ℝ} (h : ∀ S : Finset B, |∑ b ∈ S, f b| ≤ c) :
    (∑ b, |f b|) / 2 ≤ c := by
  let S := univ.filter (fun b => 0 ≤ f b)
  rw [← sum_add_sum_compl S]
  have hpos : ∑ b ∈ S, |f b| = ∑ b ∈ S, f b :=
    sum_congr rfl fun _ hb => abs_of_nonneg (mem_filter.mp hb).2
  have hneg : ∑ b ∈ Sᶜ, |f b| = -∑ b ∈ Sᶜ, f b := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b hb => abs_of_neg ?_
    simpa [S] using hb
  rw [hpos, hneg]
  linarith [(abs_le.mp (h S)).2, (abs_le.mp (h Sᶜ)).1]

/-- Trace distance multiplied by the weight of the selected outcome. -/
def disturbance (M : R → Matrix B I ℂ) (j : I) (p : ℝ) :=
  (∑ b, |(residual_hermitian M j p).eigenvalues b|) / 2

variable [Nonempty I]

theorem local_readout (shape : Protocol I R) (M : R → Matrix B I ℂ) (j : I)
    {p : ℝ} (hp : 0 ≤ p) (h : ∑ r, colMass (M r) j = p * ∑ r, mass (M r)) :
    ∃ P : Protocol I R, disturbance M j p ≤ √p * localized P M := by
  let H := residual_hermitian M j p
  let V := star H.eigenvectorUnitary
  obtain ⟨P,hP⟩ := adaptive_test shape (fun r => V.val * M r) j hp
    (by simpa only [rotate_col, rotate_all] using h)
  refine ⟨P, signed_bound H.eigenvalues (fun S => ?_)⟩
  have he := (rotated_difference M j p S V).symm.trans (spectral_subset H S)
  rw [← Complex.ofReal_injective he, ← localized_invariant V M P]
  exact hP S

theorem mean_disturbance (shape : Protocol I R) (M : R → Matrix B I ℂ)
    (p : I → ℝ) (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (h : ∀ j, ∑ r, colMass (M r) j = p j * ∑ r, mass (M r))
    {L : ℝ} (hL : ∀ P, localized P M ≤ L) :
    ∑ j, disturbance M j (p j) ≤ √(Fintype.card I) * L := by
  have hn : 0 ≤ L := le_trans (show 0 ≤ localized shape M from
    sum_nonneg fun _ _ => Real.sqrt_nonneg _) (hL shape)
  have hbound (j : I) : disturbance M j (p j) ≤ √(p j) * L := by
    obtain ⟨P,ht⟩ := local_readout shape M j (hp j) (h j)
    exact ht.trans (mul_le_mul_of_nonneg_left (hL P) (Real.sqrt_nonneg _))
  refine (sum_le_sum fun j _ => hbound j).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hn
  simpa [hs] using Real.sum_sqrt_mul_sqrt_le univ (fun _ : I => zero_le_one) hp

end Monitored.Local
