module

public import Kpz.YangianEnergy.ZeroFree

/-!
# Cross-products of finite-volume expectations

Partition functions and their unnormalized insertions are entire.
Products at consecutive volumes and split volumes still have at most
exponential growth. A geometric bound for their difference on a real
interval survives both a small normalization cost and continuation to
a complex disk.
-/
@[expose] public section
noncomputable section

open Filter Set Topology Metric

namespace Kpz.Yangian.Thermodynamic



def Growth (F : ℕ → ℂ → ℂ) :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Differentiable ℂ (F n) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖F n z‖ ≤ C^n

namespace Growth

variable {F G : ℕ → ℂ → ℂ}

theorem holomorphic (hf : Growth F) : ∀ᶠ n in atTop, Differentiable ℂ (F n) := by
  obtain ⟨_,_,h⟩ := hf
  exact h.mono fun _ hn => hn.1

theorem mul (hf : Growth F) (hg : Growth G) : Growth (fun n z => F n z * G n z) := by
  obtain ⟨A,ha,h⟩ := hf
  obtain ⟨B,hb,k⟩ := hg
  refine ⟨A*B,one_le_mul_of_one_le_of_one_le ha hb,?_⟩
  filter_upwards [h,k] with n hn kn
  refine ⟨hn.1.mul kn.1,?_⟩
  intro z hz
  rw [norm_mul,mul_pow]
  exact mul_le_mul (hn.2 z hz) (kn.2 z hz) (norm_nonneg _) (by positivity)

theorem sub (hf : Growth F) (hg : Growth G) : Growth (fun n z => F n z - G n z) := by
  obtain ⟨A,ha,h⟩ := hf
  obtain ⟨B,hb,k⟩ := hg
  refine ⟨2 * max A B,one_le_mul_of_one_le_of_one_le (by norm_num) (ha.trans (le_max_left ..)),?_⟩
  filter_upwards [h,k,eventually_ge_atTop 1] with n hn kn hp
  refine ⟨hn.1.sub kn.1,?_⟩
  intro z hz
  rw [mul_pow]
  refine (norm_sub_le ..).trans ?_
  have h₁ := (hn.2 z hz).trans (pow_le_pow_left₀ (zero_le_one.trans ha) (le_max_left A B) n)
  have h₂ := (kn.2 z hz).trans (pow_le_pow_left₀ (zero_le_one.trans hb) (le_max_right A B) n)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega : n ≠ 0)) (by positivity)

theorem resize (hf : Growth F) (k : ℕ → ℕ) (hl : ∀ n, n ≤ k n)
    (hu : ∀ n, 1 ≤ n → k n ≤ 3*n) : Growth (fun n => F (k n)) := by
  obtain ⟨A,ha,h⟩ := hf
  have ht : Tendsto k atTop atTop := tendsto_atTop_mono hl tendsto_id
  refine ⟨A^3, one_le_pow₀ ha, ?_⟩
  filter_upwards [ht.eventually h,eventually_ge_atTop 1] with n hn hp
  refine ⟨hn.1,fun z hz => (hn.2 z hz).trans ?_⟩
  rw [← pow_mul]
  exact pow_le_pow_right₀ ha (hu n hp)

theorem next (hf : Growth F) {e : ℕ} (he : e ≤ 1) : Growth (fun n => F (n+e)) :=
  hf.resize _ (by intros; omega) (by intros; omega)

theorem split (hf : Growth F) {e : ℕ} (he : e ≤ 1) : Growth (defect F e) :=
  (hf.resize (fun n => 2*n+e) (by intros; omega) (by intros; omega)).sub
    (hf.mul (hf.next he))

theorem small_of_real (hf : Growth F) {R q C : ℝ} (hR : 0 < R) (hq : 0 < q) (hq' : q < 1)
    (he : ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ R → ‖F n x‖ ≤ C * q^n) : Small F := by
  obtain ⟨A,ha,h⟩ := hf
  obtain ⟨r,hr,hr'⟩ := exists_between hq'
  obtain ⟨σ,hσ,hσ'⟩ := exists_between hr'
  have hp := hq.trans hr
  obtain ⟨s,hs,hs'⟩ := half_disk (lt_min hR one_pos) hp hσ (zero_le_one.trans ha)
  have ht : Tendsto (fun n : ℕ => C*(q/r)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hq.le hp.le) ((div_lt_one hp).mpr hr)).const_mul C
  refine ⟨s,σ,hs,hp.trans hσ,hσ',?_⟩
  filter_upwards [h,he,ht.eventually_le_const one_pos] with n hn he' ht'
  refine hs' n (F n) hn.1 (fun z hz => hn.2 z (le_min_iff.mp hz).2) ?_
  intro x hx
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (pow_pos hp _),one_mul] at ht'
  exact (he' x (le_min_iff.mp hx).1).trans ht'

theorem small_of_cost (hf : Growth F) {q C : ℝ} (hq : 0 < q) (hq' : q < 1)
    (he : ∀ a : ℝ, 1 < a → ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop,
      ∀ x : ℝ, |x| ≤ R → ‖F n x‖ ≤ C * q^n * a^(3*n)) : Small F := by
  obtain ⟨b,hb,hb',h⟩ := cube_above hq hq'
  obtain ⟨R,hR,ht⟩ := he b⁻¹ (one_lt_inv₀ hb |>.mpr hb')
  refine hf.small_of_real (C := C) hR (div_pos hq (pow_pos hb 3))
    ((div_lt_one (pow_pos hb 3)).mpr h) ?_
  filter_upwards [ht] with n hn x hx
  rw [div_pow,← mul_div_assoc,div_eq_mul_inv,← inv_pow,← inv_pow,← pow_mul]
  exact hn x hx

end Growth
end Kpz.Yangian.Thermodynamic
