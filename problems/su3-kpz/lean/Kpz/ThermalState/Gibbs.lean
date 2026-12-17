import Kpz.Lax.HS

/-!
# Finite Gibbs states and the canonical commutator identity

For a finite Hamiltonian, the unnormalised weight at inverse temperature `β`
is the matrix exponential of `-βH`. Factoring it into half weights gives
strict positivity. Differentiating a normalised expectation inserts the
centred energy. Integrating a spin commutator through imaginary time
computes the Kubo pairing used in the Yangian susceptibility formula.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The infinitesimal Heisenberg evolution `i[H,A]`. -/
abbrev spinDeriv (H A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Complex.I • (H * A - A * H)

/-- The Boltzmann weight before normalisation. -/
def weight (H : Matrix ι ι ℂ) (β : ℝ) := NormedSpace.exp (β • (-H))

/-- The partition function, viewed as a complex scalar to simplify trace identities. -/
def partition (H : Matrix ι ι ℂ) (β : ℝ) : ℂ := trace (weight H β)

/-- The expectation of `A` at inverse temperature `β` on the finite system. -/
def gibbs (H : Matrix ι ι ℂ) (β : ℝ) (A : Matrix ι ι ℂ) : ℂ :=
  trace (weight H β * A) / partition H β

/-- A centred observable. -/
def centered (H : Matrix ι ι ℂ) (β : ℝ) (A : Matrix ι ι ℂ) :=
  A - gibbs H β A • (1 : Matrix ι ι ℂ)

/-- The connected correlation, with factors in the displayed order. -/
def connected (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ) : ℂ :=
  gibbs H β (A * B) - gibbs H β A * gibbs H β B

variable (H A B : Matrix ι ι ℂ) (β : ℝ)

@[simp] theorem weight_zero : weight H 0 = 1 := by simp [weight]

theorem weight_add (s t : ℝ) : weight H (s+t) = weight H s * weight H t := by
  unfold weight
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left s).smul_right t)

@[simp] theorem weight_mul_neg : weight H β * weight H (-β) = 1 := by
  rw [← weight_add, add_neg_cancel, weight_zero]

@[simp] theorem weight_neg_mul : weight H (-β) * weight H β = 1 := by
  rw [← weight_add, neg_add_cancel, weight_zero]

theorem commute_weight {M : Matrix ι ι ℂ} (h : Commute H M) : Commute (weight H β) M :=
  (h.neg_left.smul_left β).exp_left

theorem weight_conjTranspose (hH : Hᴴ = H) : (weight H β)ᴴ = weight H β := by
  unfold weight
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_neg, hH, star_trivial]

theorem weight_factor (hH : Hᴴ = H) :
    (weight H (β/2))ᴴ * weight H (β/2) = weight H β := by
  rw [weight_conjTranspose H _ hH, ← weight_add, add_halves]

theorem partition_im (hH : Hᴴ = H) : (partition H β).im = 0 := by
  rw [partition, ← weight_factor H β hH, Kpz.Lax.trace_self_im]

theorem partition_pos [Nonempty ι] (hH : Hᴴ = H) : 0 < (partition H β).re := by
  rw [partition, ← weight_factor H β hH, ← Kpz.Lax.norm_hsEquiv_sq]
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  rw [EmbeddingLike.map_ne_zero_iff]
  intro hz
  have := weight_mul_neg H (β/2)
  rw [hz, Matrix.zero_mul] at this
  exact zero_ne_one this

theorem partition_ne_zero [Nonempty ι] (hH : Hᴴ = H) : partition H β ≠ 0 := by
  intro hz
  have := partition_pos H β hH
  rw [hz, Complex.zero_re] at this
  exact lt_irrefl _ this

@[simp] theorem gibbs_zero_matrix : gibbs H β 0 = 0 := by simp [gibbs]

@[simp] theorem gibbs_zero_beta : gibbs H 0 A = trace A / (Fintype.card ι : ℂ) := by
  simp [gibbs, partition]

theorem gibbs_one [Nonempty ι] (hH : Hᴴ = H) : gibbs H β 1 = 1 := by
  rw [gibbs, Matrix.mul_one]
  exact div_self (partition_ne_zero H β hH)

theorem gibbs_add : gibbs H β (A+B) = gibbs H β A + gibbs H β B := by
  rw [gibbs, Matrix.mul_add, trace_add, add_div, gibbs, gibbs]

theorem gibbs_sub : gibbs H β (A-B) = gibbs H β A - gibbs H β B := by
  rw [gibbs, Matrix.mul_sub, trace_sub, sub_div, gibbs, gibbs]

theorem gibbs_smul (z : ℂ) : gibbs H β (z • A) = z * gibbs H β A := by
  rw [gibbs, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc, gibbs]

@[simp] theorem gibbs_neg : gibbs H β (-A) = -gibbs H β A := by
  simp [gibbs, neg_div]

theorem gibbs_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ) :
    gibbs H β (∑ i ∈ s, f i) = ∑ i ∈ s, gibbs H β (f i) := by
  simp only [gibbs, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]

theorem gibbs_centered_mul :
    gibbs H β (centered H β A * B) = connected H β A B := by
  rw [centered, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, gibbs_sub, gibbs_smul, connected]

theorem gibbs_cycle (hA : Commute H A) : gibbs H β (A*B) = gibbs H β (B*A) := by
  rw [gibbs, gibbs, ← Matrix.mul_assoc, (commute_weight H β hA).eq,
    Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem gibbs_spinDeriv (hA : Commute H A) : gibbs H β (spinDeriv A B) = 0 := by
  rw [spinDeriv, gibbs_smul, gibbs_sub, gibbs_cycle H A B β hA, sub_self, mul_zero]

omit [DecidableEq ι] in
theorem spinDeriv_mul (A B C : Matrix ι ι ℂ) :
    spinDeriv A (B*C) = spinDeriv A B * C + B * spinDeriv A C := by
  simp only [spinDeriv, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_assoc, smul_sub]
  abel

omit [DecidableEq ι] in
theorem spinDeriv_swap : spinDeriv A B = -spinDeriv B A := by
  simp only [spinDeriv, ← smul_neg, neg_sub]

theorem gibbs_integration_by_parts :
    gibbs H β (spinDeriv H A * B) = -gibbs H β (A * spinDeriv H B) := by
  have h := gibbs_spinDeriv H H (A*B) β (Commute.refl _)
  rw [spinDeriv_mul, gibbs_add] at h
  exact eq_neg_of_add_eq_zero_left h

open Kpz.Lax in
theorem gibbs_norm_sq [Nonempty ι] (hH : Hᴴ = H) :
    (gibbs H β (Aᴴ * A)).re = ‖hsEquiv (A * weight H (β/2))‖^2 / (partition H β).re := by
  have hZ : ((partition H β).re : ℂ) = partition H β := by
    apply Complex.ext <;> simp [partition_im H β hH]
  rw [gibbs, norm_hsEquiv_sq, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc _ A (weight H (β/2)), Matrix.mul_assoc _ Aᴴ A,
    Matrix.trace_mul_cycle _ _ (weight H (β/2)),
    weight_conjTranspose H _ hH, ← weight_add, add_halves]
  rw [← hZ, Complex.div_ofReal_re, Complex.ofReal_re]

theorem gibbs_positive [Nonempty ι] (hH : Hᴴ = H) (hA : A ≠ 0) :
    0 < (gibbs H β (Aᴴ * A)).re := by
  rw [gibbs_norm_sq H A β hH]
  refine div_pos (sq_pos_of_pos (norm_pos_iff.mpr ?_)) (partition_pos H β hH)
  rw [EmbeddingLike.map_ne_zero_iff]
  intro hz
  apply hA
  rw [← Matrix.mul_one A, ← weight_mul_neg H (β/2), ← Matrix.mul_assoc, hz, Matrix.zero_mul]



omit [DecidableEq ι] in
theorem hasDerivAt_trace {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => trace (f u)) (trace f') t := by
  let T := (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  exact T.hasFDerivAt.comp_hasDerivAt t hf

theorem hasDerivAt_weight :
    HasDerivAt (weight H) (weight H β * (-H)) β :=
  hasDerivAt_exp_smul_const (-H) β

theorem hasDerivAt_partition :
    HasDerivAt (partition H) (-trace (weight H β * H)) β := by
  exact (hasDerivAt_trace (hasDerivAt_weight H β)).congr_deriv (by rw [Matrix.mul_neg, trace_neg])

theorem hasDerivAt_gibbs [Nonempty ι] (hH : Hᴴ = H) :
    HasDerivAt (fun t => gibbs H t A) (-connected H β H A) β := by
  have hn := partition_ne_zero H β hH
  have ht := hasDerivAt_trace ((hasDerivAt_weight H β).mul_const A)
  refine (ht.div (hasDerivAt_partition H β) hn).congr_deriv ?_
  simp only [connected, gibbs, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, trace_neg]
  field_simp
  ring

theorem continuous_gibbs [Nonempty ι] (hH : Hᴴ = H) :
    Continuous (fun t => gibbs H t A) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gibbs H A t hH).continuousAt

theorem continuous_connected [Nonempty ι] (hH : Hᴴ = H) :
    Continuous (fun t => connected H t A B) :=
  (continuous_gibbs H (A*B) hH).sub ((continuous_gibbs H A hH).mul (continuous_gibbs H B hH))

theorem hasDerivAt_gibbs_obs {f : ℝ → Matrix ι ι ℂ} {f' : Matrix ι ι ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => gibbs H β (f u)) (gibbs H β f') t :=
  (hasDerivAt_trace (hf.const_mul (weight H β))).div_const (partition H β)

end Kpz.ThermalState
