import Kpz.ThermalTransport.StaticDecay

/-!
# The Gibbs space from convergence alone

The finite chain estimate gives exponential clustering in the limiting
state at each finite inverse temperature. The number of bilaterally
removed layers gives half the logarithmic decay rate per site. Shifting
the box before taking the limit handles negative displacements.
-/

noncomputable section

open Filter Kpz.Setting Kpz.ThermalState Real
open scoped Topology ComplexConjugate Matrix

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {M : ℝ}

namespace Decay

variable (B : Buffer M)

def rate := log B.q / 2

def factor (d : ℕ) := (d:ℝ)^2 * exp (rate B)

def coefficient (d : ℕ) := B.coeff * (d:ℝ) * exp (3*rate B)

theorem rate_pos : 0 < rate B := half_pos (log_pos B.rate)

theorem factor_ge : 1 ≤ factor B d := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.one_le
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd)
    (one_le_exp_iff.mpr (rate_pos B).le)

theorem coefficient_ge : 1 ≤ coefficient B d := by
  have h := rate_pos B
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_two.trans B.two_le) (by exact_mod_cast NeZero.one_le))
    (one_le_exp_iff.mpr (by positivity))

private theorem step_factor (m r s : ℕ) :
    exp (rate B * (m:ℝ)) ≤ B.q^(steps m r s) * exp (3*rate B) *
      exp (rate B)^(r+s) := by
  have h₁ : (m:ℝ) ≤ 2*steps m r s + 3 + (↑(r+s):ℝ) := by
    exact_mod_cast (show m ≤ 2*steps m r s + 3 + (r+s) by unfold steps; omega)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (rate_pos B).le
  calc
    _ ≤ exp ((steps m r s:ℝ) * log B.q + 3*rate B + (↑(r+s):ℝ) * rate B) := by
      apply exp_le_exp.mpr
      unfold rate at *
      linarith
    _ = _ := by
      rw [exp_add,exp_add,exp_nat_mul,exp_log (one_pos.trans B.rate),exp_nat_mul]

omit [NeZero d] in
private theorem coefficient_sq :
    B.coeff * (d:ℝ)^2 * exp (3*rate B) ≤ (coefficient B d)^2 := by
  have h := rate_pos B
  have h₁ : 1 ≤ B.coeff := one_le_two.trans B.two_le
  have h₂ : 1 ≤ exp (3*rate B) := one_le_exp_iff.mpr (by positivity)
  calc
    _ ≤ B.coeff^2 * (d:ℝ)^2 * exp (3*rate B)^2 := by
      gcongr <;> nlinarith
    _ = _ := by unfold coefficient; ring

theorem bound {v w : Loc d} {r s m : ℕ} {z : ℂ}
    (h : ‖z‖ * B.q^(steps m r s) ≤
      B.coeff * ((d:ℝ)^(2*r+1) * ‖v‖) * ((d:ℝ)^(2*s+1) * ‖w‖)) :
    ‖z‖ ≤ (coefficient B d)^2 * (factor B d)^(r+s) * ‖v‖ * ‖w‖ *
      exp (-(rate B * (m:ℝ))) := by
  rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
  calc
    _ ≤ ‖z‖ * (B.q^(steps m r s) * exp (3*rate B) * exp (rate B)^(r+s)) :=
      mul_le_mul_of_nonneg_left (step_factor B m r s) (norm_nonneg _)
    _ = (‖z‖ * B.q^(steps m r s)) * exp (3*rate B) * exp (rate B)^(r+s) := by ring
    _ ≤ (B.coeff * ((d:ℝ)^(2*r+1) * ‖v‖) * ((d:ℝ)^(2*s+1) * ‖w‖)) *
        exp (3*rate B) * exp (rate B)^(r+s) := by gcongr
    _ = (B.coeff * (d:ℝ)^2 * exp (3*rate B)) * (factor B d)^(r+s) * ‖v‖ * ‖w‖ := by
      simp only [factor,pow_add,mul_pow,pow_mul]
      ring
    _ ≤ _ := by
      have hpos := one_pos.trans_le (factor_ge (d := d) B)
      gcongr
      exact coefficient_sq B

end Decay

/-- Existence of a thermodynamic covariance independent of the center.
The covariance is the ordinary connected pair with an adjoint in the first entry, in the state with the field `f`. -/
def CovarianceLimit (η : Bond d) (β : ℝ) (f : Yangian.One d) (Q : Loc d → Loc d → ℂ) : Prop :=
  ∀ v w : Loc d, ∀ x : ℤ, Tendsto (fun n : ℕ =>
    covariance (fieldEnergy η β f (edges n)) (inBox n x v) (inBox n x w) 1) atTop (𝓝 (Q v w))

namespace CovarianceLimit

variable {f : Yangian.One d} {Q : Loc d → Loc d → ℂ} (hf : η.Conserves f) (hh : fᴴ = f) (h : CovarianceLimit η β f Q)
include hh h

theorem reverse (v w : Loc d) (m : ℤ) :
    conj (Q v (translate m w)) = Q w (translate (-m) v) := by
  apply tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (h v (translate m w) 0))
  have he n : inBox n (-m) (translate (-m) v) = inBox n 0 v := by
    simpa using inBox_translate n 0 (-m) v
  simpa only [Function.comp_def,covariance_conj _ _ _ _ (fieldEnergy_herm η β hh _),box_shift,he] using
    h w (translate (-m) v) (-m)

include hf in
theorem nonnegative_shift (B : Buffer (correctionBound η (β/2)))
    {v w : Loc d} {r s : ℕ} (hv : Supported v r) (hw : Supported w s) (m : ℕ) :
    ‖Q v (translate m w)‖ ≤ (Decay.coefficient B d)^2 * (Decay.factor B d)^(r+s) *
      ‖v‖ * ‖w‖ * exp (-(Decay.rate B * (m:ℝ))) := by
  apply Decay.bound (m := m) B
  apply le_of_tendsto ((h v (translate m w) 0).norm.mul_const _)
  exact (eventually_ge_atTop (r+s+m)).mono fun n hn =>
    finite_covariance_bound hf hh B (η := η) (β := β) le_rfl hv hw m n hn

include hf in
theorem cluster (B : Buffer (correctionBound η (β/2)))
    (v w : Loc d) (r s : ℕ) (hv : Supported v r) (hw : Supported w s) (m : ℤ) :
    ‖Q v (translate m w)‖ ≤ (Decay.coefficient B d)^2 * (Decay.factor B d)^(r+s) *
      ‖v‖ * ‖w‖ * exp (-(Decay.rate B * |(m:ℝ)|)) := by
  rcases le_total 0 m with hm | hm
  · simpa [Int.natCast_natAbs,abs_of_nonneg hm,abs_of_nonneg
      (show 0 ≤ (m:ℝ) by exact_mod_cast hm)] using h.nonnegative_shift hf hh B hv hw m.natAbs
  · rw [← Complex.norm_conj,h.reverse hh]
    rw [Nat.add_comm r s,mul_right_comm _ ‖v‖ ‖w‖]
    simpa [Int.natCast_natAbs,abs_of_nonpos hm,abs_of_nonpos
      (show (m:ℝ) ≤ 0 by exact_mod_cast hm)] using h.nonnegative_shift hf hh B hw hv m.natAbs

end CovarianceLimit

/-- Static convergence by itself suffices to construct the Gibbs
Hilbert space with all quantitative clustering inputs. -/
def GibbsLimit.of_converges (η : Bond d) (β : ℝ) {f : Yangian.One d} (hf : η.Conserves f) (hh : fᴴ = f)
    (h : ∀ v w : Loc d, ∃ z : ℂ, ∀ x : ℤ, Tendsto (fun n : ℕ =>
      covariance (fieldEnergy η β f (edges n)) (inBox n x v) (inBox n x w) 1) atTop (𝓝 z)) :
    GibbsLimit η β f := by
  choose Q hQ using h
  have hc : CovarianceLimit η β f Q := hQ
  let B := Classical.choice (buffer_exists (one_le_correctionBound η (β/2)))
  exact ⟨hf,hh,Q,hQ,Decay.coefficient B d,Decay.factor B d,Decay.rate B,
    Decay.coefficient_ge B,Decay.factor_ge B,Decay.rate_pos B,hc.cluster hf hh B⟩

end Kpz.ThermalTransport
