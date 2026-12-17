import Kpz.YangianCorrected.Jets

/-!
# Controlling the first Taylor remainder on a disc

A bound on the function gives a bound on its first nonzero coefficient
and then on the next-order error. The constants are independent of
the matrix dimension.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment
open Metric Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R M : ℝ} {f : ℂ → E} {y : E} {n : ℕ}

lemma schwarz_order (hd : DifferentiableOn ℂ f (ball 0 R)) (h₀ : f 0 = 0)
    (hm : ∀ z, ‖z‖ < R → ‖f z‖ ≤ M)
    (he : f =o[𝓝 0] (fun z : ℂ => ‖z‖^n)) {z : ℂ} (hz : ‖z‖ < R) :
    ‖f z‖ ≤ M*(‖z‖/R)^(n+1) := by
  have h := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd
    (R₂:=M) (n:=n) (by simpa [Set.MapsTo,h₀,mem_ball,mem_closedBall] using hm)
    (by simpa [h₀] using he) (mem_ball_zero_iff.mpr hz)
  simpa [h₀] using h

lemma first_bound (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (h₀ : f 0 = 0)
    (hm : ∀ z, ‖z‖ < R → ‖f z‖ ≤ M)
    (he : (fun z => f z - z^(n+1) • y) =o[𝓝 0] (fun z : ℂ => ‖z‖^(n+1))) :
    R^(n+1) * ‖y‖ ≤ M := by
  have hpow (j k : ℕ) (hjk : j < k) :
      (fun z : ℂ => ‖z‖^k) =o[𝓝 0] (fun z : ℂ => ‖z‖^j) := by
    simpa [norm_pow] using (isLittleO_pow_pow (𝕜:=ℂ) hjk).norm_left.norm_right
  have hterm : (fun z : ℂ => z^(n+1) • y) =o[𝓝 0] (fun z : ℂ => ‖z‖^n) := by
    have ht := (isLittleO_pow_pow (𝕜:=ℂ) (Nat.lt_succ_self n)).smul_isBigO
      (isBigO_const_of_tendsto (tendsto_const_nhds (x:=y)) (one_ne_zero : (1:ℂ) ≠ 0))
    simpa only [smul_eq_mul,mul_one,norm_pow] using ht.norm_right
  have hsmall : f =o[𝓝 0] (fun z : ℂ => ‖z‖^n) := by
    simpa using (he.trans (hpow _ _ (Nat.lt_succ_self n))).add hterm
  by_contra! h
  let ε := (‖y‖ - M/R^(n+1))/2
  have hε : 0 < ε := by
    have hi := (div_lt_iff₀ (by positivity : 0 < R^(n+1))).mpr
      (by simpa [mul_comm] using h : M < ‖y‖*R^(n+1))
    unfold ε
    linarith
  have hj : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < R ∧
      ‖f z - z^(n+1) • y‖ ≤ ε * ‖‖z‖^(n+1)‖ ∧ z ≠ 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hR),
      (he.bound hε).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz h₁ h₂
    exact ⟨mem_ball_zero_iff.mp hz,h₁,h₂⟩
  obtain ⟨z,hz,h₁,h₂⟩ := hj.exists
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_sub_rev] at h₁
  have hb := (norm_le_norm_sub_add _ _).trans
    (add_le_add h₁ (schwarz_order hd h₀ hm hsmall hz))
  rw [norm_smul,norm_pow,div_pow] at hb
  have hl : ‖y‖ ≤ ε + M/R^(n+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < ‖z‖^(n+1) by positivity)
    exact hb.trans_eq (by ring)
  linarith only [hε,show ‖y‖ ≤ ε + M/R^(n+1) from hl,show 2*ε = ‖y‖-M/R^(n+1) by unfold ε;ring]

lemma first_remainder (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (h₀ : f 0 = 0)
    (hm : ∀ z, ‖z‖ < R → ‖f z‖ ≤ M)
    (he : (fun z => f z - z^(n+1) • y) =o[𝓝 0] (fun z : ℂ => ‖z‖^(n+1)))
    {z : ℂ} (hz : ‖z‖ < R) :
    ‖f z - z^(n+1) • y‖ ≤ 2*M*(‖z‖/R)^(n+2) := by
  have hh := first_bound hR hd h₀ hm he
  refine schwarz_order (f:=fun z => f z - z^(n+1) • y)
    (by fun_prop) (by simp [h₀]) ?_ he hz
  intro x hx
  rw [two_mul]
  refine (norm_sub_le ..).trans (add_le_add (hm x hx) ?_)
  rw [norm_smul,norm_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx.le _)
    (norm_nonneg _)).trans hh

end Kpz.ThermalTransport.FiniteRow.SpinMoment

