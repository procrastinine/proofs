module

public import Quench.Protocol.Reduction

/-!
# From an entropy estimate to a coherent estimate

Two applications of the binary mixture inequality control the
entropy cost of a difference plus a multiple of a third state.
This suffices for the polarization argument, even when the
combination has arbitrarily small norm.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open scoped InnerProductSpace

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S : Reduction E H} {ρ : Density H} {T : E →ₗ[ℂ] E} {D b C : ℝ}

def EntropyEstimate (S : Reduction E H) (ρ : Density H) (T : E →ₗ[ℂ] E) (C b : ℝ) :=
  ∀ v : E, ‖⟪T v,v⟫_ℂ‖ ≤ C * (‖v‖^2 * (1+(S.state v).relative ρ)^b)

theorem Reduction.cost_le {v : E} (hρ : ρ.Faithful) (hv : ‖v‖ ≤ 1)
    (hd : (S.state v).relative ρ ≤ D) : S.cost ρ v ≤ D :=
  (mul_le_of_le_one_left (hρ.supported _).relative_nonneg
    (pow_le_one₀ (norm_nonneg _) hv)).trans hd

theorem Reduction.cost_plus [FiniteDimensional ℂ H] (hρ : ρ.Faithful)
    {x u v : E} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (he : (S.state x).relative ρ ≤ D) (hf : S.cost ρ u ≤ D)
    (hg : (S.state v).relative ρ ≤ D) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    S.cost ρ (v-u + z • x) ≤ 16*D + 24 := by
  have h₀ : 0 ≤ D := (hρ.supported _).relative_nonneg.trans he
  have hx' := Reduction.cost_le hρ hx he
  have hu' := hf
  have hv' := Reduction.cost_le hρ hv hg
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₁ : S.cost ρ (v-u) ≤ 4*D+4 := by
    apply (S.cost_sub hρ v u).trans
    have h₁ := pow_le_one₀ (norm_nonneg _) hu (n := 2)
    have h₂ := pow_le_one₀ (norm_nonneg _) hv (n := 2)
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 2*(‖v‖^2 + ‖u‖^2)) hl]
  have h₂ : S.cost ρ (z • x) ≤ 4*D := by
    rw [S.cost_smul]
    exact mul_le_mul (by nlinarith [norm_nonneg z]) hx'
      (mul_nonneg (sq_nonneg _) (hρ.supported _).relative_nonneg) (by norm_num)
  have h₃ : ‖v-u‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  have h₄ : ‖z • x‖ ≤ 2 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans hz
  apply (S.cost_add hρ (v-u) (z • x)).trans
  nlinarith [norm_nonneg (v-u),norm_nonneg (z • x),
    mul_le_of_le_one_right (by positivity : 0 ≤ 2*(‖v-u‖^2 + ‖z • x‖^2)) hl]

theorem entropy_power {r t M : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hb : 0 ≤ b)
    (hh : r^2 * t ≤ M) :
    r^2 * t ^ b ≤ M ^ b * r ^ (1-2*b+1) := by
  have he : r ^ (1-2*b+1) * (r^2) ^ b = r^2 := by
    rw [← Real.rpow_natCast_mul hr.le,← Real.rpow_add hr,
      show 1-2*b+1+(↑(2:ℕ):ℝ)*b = ↑(2:ℕ) by push_cast; ring,Real.rpow_natCast]
  calc
    _ = (r^2*t)^b * r^(1-2*b+1) := by
      rw [Real.mul_rpow (sq_nonneg _) ht]
      calc
        _ = (r ^ (1-2*b+1) * (r^2)^b) * t ^ b := by rw [he]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hh hb) (Real.rpow_nonneg hr.le _)

theorem EntropyEstimate.coherent_of_cost [FiniteDimensional ℂ H] (h : EntropyEstimate S ρ T C b)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (hρ : ρ.Faithful)
    {x u v : E} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (he : (S.state x).relative ρ ≤ D) (hf : S.cost ρ u ≤ D)
    (hg : (S.state v).relative ρ ≤ D) :
    Coherent T x (v-u) (C * (16*D+40)^b) (1-2*b) := by
  intro z hz
  let w := v-u + z • x
  have hw : ‖w‖ ≤ 4 := by
    apply (norm_add_le _ _).trans
    rw [norm_smul]
    linarith [norm_sub_le v u,mul_le_of_le_one_right (norm_nonneg z) hx]
  have hd : ‖w‖^2 * (1+(S.state w).relative ρ) ≤ 16*D+40 := by
    have hh : S.cost ρ w ≤ 16*D+24 := Reduction.cost_plus hρ hx hu hv he hf hg hz
    unfold Reduction.cost at hh
    nlinarith [norm_nonneg w]
  apply (h w).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rcases (norm_nonneg w).eq_or_lt with h0|h0
  · rw [← h0]
    have hh := (hρ.supported _).relative_nonneg.trans he
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg le_rfl _)
  exact entropy_power h0 (add_nonneg zero_le_one (hρ.supported _).relative_nonneg) hb hd
theorem EntropyEstimate.coherent [FiniteDimensional ℂ H] (h : EntropyEstimate S ρ T C b)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (hρ : ρ.Faithful)
    {x u v : E} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (he : (S.state x).relative ρ ≤ D) (hf : (S.state u).relative ρ ≤ D)
    (hg : (S.state v).relative ρ ≤ D) :
    Coherent T x (v-u) (C * (16*D+40)^b) (1-2*b) :=
  h.coherent_of_cost hc hb hρ hx hu hv he (Reduction.cost_le hρ hu hf) hg

theorem EntropyEstimate.mixed [FiniteDimensional ℂ H] (h : EntropyEstimate S ρ T C b)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (ht : b < 1/2) (hρ : ρ.Faithful)
    {x v : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (he : (S.state x).relative ρ ≤ D) (hg : (S.state v).relative ρ ≤ D) :
    ‖⟪x,T v⟫_ℂ‖ ≤ C * (16*D+40)^b * 2 ^ (1-2*b+1) := by
  have hd := (hρ.supported _).relative_nonneg.trans he
  have hh := h.coherent_of_cost (u := 0) hc hb hρ hx.le (by simp) hv.le he
    (by simpa [Reduction.cost] using hd) hg
  rw [sub_zero] at hh
  simpa only [hv,Real.one_rpow,mul_one] using
    hh.cross (by positivity) (by linarith) hx.le (by linarith)

end Quench.Protocol
end
