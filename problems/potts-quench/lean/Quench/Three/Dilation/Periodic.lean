module

public import Quench.Three.Dilation.Shift
public import Quench.Response.Reflection
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Uniqueness on a period strip with two-sided exponential bounds
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


open Complex
variable {g : ℂ → ℂ}

def descend (g : ℂ → ℂ) (z : ℂ) := g (log z/2)

theorem descend_exp (hp : Function.Periodic g (π/2*I)) (z : ℂ) :
    descend g (exp (2*z)) = g z := by
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (exp_log (exp_ne_zero (2*z)))
  rw [descend,hn,show (2*z + n*(2*π*I))/2 = z + ↑(2*n:ℤ) * (π/2*I) by push_cast; ring]
  exact hp.int_mul _ z

theorem descend_even (hp : Function.Periodic g (π/2*I)) (z : ℂ) :
    descend g (-z) = descend g z := by
  by_cases hz : z = 0
  · simp [hz]
  have h : exp (2*(log z/2+π/2*I)) = -z := by
    rw [show (2:ℂ)*(log z/2+π/2*I) = log z+π*I by ring,exp_add_pi_mul_I,exp_log hz]
  rw [← h,descend_exp hp,hp _]
  rfl

theorem descend_diff (hd : Differentiable ℂ g) (hp : Function.Periodic g (π/2*I))
    {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (descend g) z := by
  have h (w : ℂ) (hw : w ∈ slitPlane) : DifferentiableAt ℂ (descend g) w :=
    (hd _).comp w ((differentiableAt_log hw).div_const 2)
  by_cases h₀ : z ∈ slitPlane
  · exact h z h₀
  have hh : -z ∈ slitPlane := by
    rw [mem_slitPlane_iff] at h₀ ⊢
    push Not at h₀
    have he : z.re ≠ 0 := fun he => hz (Complex.ext he h₀.2)
    exact Or.inl (by rw [neg_re]; exact neg_pos.mpr (lt_of_le_of_ne h₀.1 he))
  have he : descend g = fun w => descend g (-w) := funext fun _ => (descend_even hp _).symm
  rw [he]
  exact (h _ hh).comp z (differentiableAt_id.neg)

theorem subpole {f : ℂ → ℂ} {M : ℝ} (h : ∀ z : ℂ, z ≠ 0 →
    ‖f z‖ ≤ M * Real.exp (3 * (|Real.log ‖z‖|/2))) :
    Tendsto (fun z => z^2*f z) (𝓝[≠] 0) (𝓝 0) := by
  have ht := Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := ℂ))
  have hh := (Real.tendsto_exp_atBot.comp
    (ht.const_mul_atBot (by norm_num : 0 < (1/2:ℝ)))).const_mul M
  rw [mul_zero] at hh
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [ht.eventually (eventually_le_atBot 0),self_mem_nhdsWithin] with z hz hn
  change Real.log ‖z‖ ≤ 0 at hz
  have hz' : z ≠ 0 := hn
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (h z hz') (by positivity)).trans_eq ?_
  change _ = M * Real.exp (1/2 * Real.log ‖z‖)
  rw [abs_of_nonpos hz,mul_left_comm,← Real.exp_log (pow_pos (norm_pos_iff.mpr hz') 2),
    Real.log_pow,← Real.exp_add]
  congr 2
  push_cast
  ring

theorem periodic_constant (hd : Differentiable ℂ g) (hp : Function.Periodic g (π/2*I))
    (hb : ∃ M : ℝ, ∀ z : ℂ, |z.im| ≤ π → ‖g z‖ ≤ M * Real.exp (3*|z.re|)) (z : ℂ) :
    g z = g 0 := by
  obtain ⟨M,hM⟩ := hb
  have hc (w : ℂ) : ‖descend g w‖ ≤ M * Real.exp (3 * (|Real.log ‖w‖|/2)) := by
    have hi : |(log w / 2).im| ≤ π := by
      rw [← Complex.ofReal_ofNat (n := 2),div_ofReal_im,log_im,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith [abs_arg_le_pi w,Real.pi_pos]
    have hw := hM (log w/2) hi
    rwa [← Complex.ofReal_ofNat (n := 2),div_ofReal_re,log_re,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hw
  rw [← descend_exp hp z,← descend_exp hp 0]
  refine even_rigidity (descend_even hp) (fun _ hz => descend_diff hd hp hz)
    (subpole (M := M) fun w _ => hc w) (subpole (M := M) ?_) (exp_ne_zero _) (exp_ne_zero _)
  intro w _
  simpa only [norm_inv,Real.log_inv,abs_neg] using hc w⁻¹

end Quench.Potts.Three.Magnetic.Dilation
end
