import Kpz.YangianEnergy.AnalyticRatio

/-!
# Uniform continuation with a spectator parameter

The numerator may depend on an additional parameter. The same complex
neighbourhood works for every parameter in a set on which the real
increments and the complex growth have common bounds.
-/

noncomputable section
open Filter Topology Set Metric
open Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalDefect

variable {ι : Type} {P : ℕ → ℂ → ℂ} {S : Set ι} {N : ℕ → ℂ → ι → ℂ}

/-- A uniform exponential bound, with no topology required on the parameter. -/
def Controlled (S : Set ι) (N : ℕ → ℂ → ι → ℂ) :=
  ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ i ∈ S,
    Differentiable ℂ (fun z => N n z i) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖N n z i‖ ≤ A^n

def cross (N : ℕ → ℂ → ι → ℂ) (P : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) (i : ι) :=
  N (n+1) z i * P n z - N n z i * P (n+1) z

def quotients (N : ℕ → ℂ → ι → ℂ) (P : ℕ → ℂ → ℂ) (n : ℕ) (p : ℂ × ι) :=
  N n p.1 p.2 / P n p.1

lemma Controlled.cross_growth (hn : Controlled S N) (hp : Growth P) :
    Controlled S (cross N P) := by
  obtain ⟨a,ha,h⟩ := hn
  obtain ⟨b,hb,g⟩ := hp
  let k := max a b
  have hk : 1 ≤ k := le_max_of_le_left ha
  have hk' : 0 < k := one_pos.trans_le hk
  refine ⟨2*k^3,one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hk),?_⟩
  filter_upwards [g,h,(tendsto_add_atTop_nat 1).eventually g,
    (tendsto_add_atTop_nat 1).eventually h,eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅
  intro i hi
  refine ⟨((h₄ i hi).1.mul h₁.1).sub ((h₂ i hi).1.mul h₃.1),?_⟩
  intro z hz
  unfold ThermalDefect.cross
  have hm : a ≤ k := le_max_left _ _
  have hl : b ≤ k := le_max_right _ _
  have hx (j m : ℕ) (hj : j+m ≤ 3*n) {x y : ℂ} (he : ‖x‖ ≤ a^j) (ht : ‖y‖ ≤ b^m) :
      ‖x*y‖ ≤ k^(3*n) := by
    rw [norm_mul]
    refine (mul_le_mul he ht (norm_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (pow_le_pow_right₀ hk hj)
    rw [pow_add]
    gcongr
  refine (norm_sub_le _ _).trans ((add_le_add
    (hx (n+1) n (by omega) ((h₄ i hi).2 z hz) (h₁.2 z hz))
    (hx n (n+1) (by omega) ((h₂ i hi).2 z hz) (h₃.2 z hz))).trans ?_)
  rw [← two_mul,mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)

theorem Controlled.disk (hn : Controlled S N) (hp : Normalized P)
    {q C : ℝ} (hq : 0 < q) (hq' : q < 1) (hc : 0 ≤ C)
    (hh : ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ 1 → ∀ i ∈ S,
      ‖quotients N P (n+1) (x,i) - quotients N P n (x,i)‖ ≤ C*q^n) :
    ∃ R σ : ℝ, 0 < R ∧ 0 < σ ∧ σ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ i ∈ S,
      ∀ z : ℂ, ‖z‖ < R → ‖cross N P n z i‖ ≤ σ^n := by
  obtain ⟨a,ha,h⟩ := hn.cross_growth hp.entire
  obtain ⟨b,hb,hb',hbq⟩ := cube_above hq hq'
  obtain ⟨s,hs,hs'⟩ := hp.slow b⁻¹ ((one_lt_inv₀ hb).mpr hb')
  let r := q/b^3
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < b^3)).mpr (by simpa using hbq)
  obtain ⟨u,hu,hu'⟩ := exists_between hr'
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hu'
  have hv := hr.trans hu
  obtain ⟨R,hR,h₀⟩ := half_disk (lt_min hs one_pos) hv hσ (zero_le_one.trans ha)
  have ht : Tendsto (fun n : ℕ => C*(r/u)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hr.le hv.le) ((div_lt_one hv).mpr hu)).const_mul C
  refine ⟨R,σ,hR,hv.trans hσ,hσ',?_⟩
  have hm := hs'.and hp.real
  filter_upwards [h,hh,hm,(tendsto_add_atTop_nat 1).eventually hm,
    eventually_ge_atTop 1,ht.eventually_le_const one_pos] with n hg hd h₁ h₂ hn ht'
  intro i hi
  refine h₀ n (fun z => cross N P n z i) (hg i hi).1 (fun z hz =>
    (hg i hi).2 z (le_min_iff.mp hz).2) ?_
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := le_min_iff.mp hx
  have he : P n x ≠ 0 := by
    intro hz
    simpa [hz] using (h₁.2 x).2
  have hf : P (n+1) x ≠ 0 := by
    intro hz
    simpa [hz] using (h₂.2 x).2
  have h₃ := hd x hx₂ i hi
  change ‖_ / P (n+1) x - _ / P n x‖ ≤ _ at h₃
  rw [div_sub_div _ _ hf he,norm_div,div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero hf he)),
    norm_mul] at h₃
  have hk : ‖P (n+1) x‖ * ‖P n x‖ ≤ (b⁻¹)^(3*n) := by
    refine (mul_le_mul (h₂.1 x hx₁) (h₁.1 x hx₁) (norm_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ ((one_lt_inv₀ hb).mpr hb').le (by omega)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hv _),one_mul] at ht'
  rw [show r = q/b^3 by rfl,div_pow,← mul_div_assoc,div_eq_mul_inv,← inv_pow,← inv_pow,← pow_mul] at ht'
  rw [mul_comm (P (n+1) x)] at h₃
  exact h₃.trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans ht')

end Kpz.ThermalDefect
