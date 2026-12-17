import Kpz.ModeExclusion.PulseTune
import Kpz.ModeExclusion.PhysicalWitness

/-!
# A simultaneous choice of intensity and meshes in the iterated limit
-/
noncomputable section
open Filter Topology MeasureTheory Real Set
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.LaxFamily
open scoped NNReal ENNReal

namespace Kpz.ModeExclusion.Quantum

variable {d n k m : ℕ} {S : Kpz.LaxFamily.Setting n d}
    {N b v ε δ C H B t s : ℝ} {c : Cutoff} {J : ℕ}

open Kpz.ModeExclusion.Poisson Kpz.Fibre
open RectangleModule Kpz.Rows Kpz.Setting
set_option maxRecDepth 4096
variable [NeZero d] [NeZero (d-1)] {hS : IsDefiningSU S}
  {a b₀ : ℕ} {hb : UniformBounds c d B} {hs : 4 < s}

open Microscopic
variable {P w L M : ℕ}


lemma dyadic_cover {M : ℕ} (hM : 0 < M) :
    ∃ r : ℕ, ((2:ℝ)^r)^64 ≤ M ∧ (M:ℝ) ≤ 2^64*((2:ℝ)^r)^64 := by
  let r := Nat.log (2^64) M
  have h₁ : (((2:ℝ)^64)^r) ≤ M := by exact_mod_cast Nat.pow_log_le_self (2^64) hM.ne'
  have h₂ : (M:ℝ) ≤ ((2:ℝ)^64)^(r+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2^64) M).le
  rw [pow_succ',←pow_mul,mul_comm (64:ℕ),pow_mul] at h₂
  rw [←pow_mul,mul_comm (64:ℕ),pow_mul] at h₁
  exact ⟨r,h₁,h₂⟩

lemma dyadic_tune {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ M : ℕ in atTop, ∃ s : ℝ, D ≤ s ∧ s^64 ≤ M ∧ √M ≤ 2^32*s^32 ∧
      (∃ w : ℕ, (w:ℝ) = s) ∧
      ∃ J : ℕ, (2:ℝ)^J = (s^68)^7 ∧ (J:ℝ) ≤ 476*s := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2^64*D^64))]
    with M hM hm
  obtain ⟨r,h₁,h₂⟩ := dyadic_cover hM
  have h₃ := le_of_mul_le_mul_left (hm.trans h₂) (by norm_num : (0:ℝ) < 2^64)
  refine ⟨2^r,(pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by decide : (64:ℕ) ≠ 0)).mp h₃,h₁,?_,⟨2^r,by simp⟩,476*r,?_,?_⟩
  · rw [Real.sqrt_le_iff, mul_pow,←pow_mul (2:ℝ) 32 2,←pow_mul ((2:ℝ)^r) 32 2]
    exact ⟨by positivity,h₂⟩
  · simp only [←pow_mul]
    congr 1
    ring
  · push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Nat.lt_two_pow_self (n:=r)).le)
      (by norm_num)

set_option maxHeartbeats 400000 in
theorem simultaneous (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hb : UniformBounds c d B) (ht : 0 < t) (ha₁ : 1 ≤ a) (ha : a < d)
    {u : ℝ} (hu : 1 ≤ u) (D : ℝ) :
    ∀ᶠ p in spatialLimit, ∃ s : ℝ, ∃ hs : 4 < s, D ≤ s ∧
      √p.1 ≤ 2^32*s^32 ∧
      displacement hS hb hs p.2 t (witness hS ha₁ ha p.2 p.1) ≤
        (2*stackFactor S B t + 8*‖witness hS ha₁ ha p.2 p.1‖)/s ∧
      ∃ k : ℕ, 1 ≤ k ∧ (k:ℝ) ≤ p.2^2/u ∧ (p.2:ℝ)^2/k ≤ 4*u ∧
        ∀ i, Component hS hb hs p.2 t k i := by
  obtain ⟨P,hp,h₁⟩ := ((all_components hS hP hb ht).and (eventually_ge_atTop 12)).exists
  obtain ⟨A,hA⟩ := eventually_atTop.mp hp
  let F := max 5 (max D (max u (max A (16*d*B*(1+|t|)^6))))
  have hf : 1 ≤ F := (by norm_num : (1:ℝ) ≤ 5).trans (le_max_left _ _)
  rw [spatialLimit,eventually_curry_iff]
  filter_upwards [dyadic_tune hf] with M hM
  obtain ⟨s,hs,hM',hM'',⟨w,hw⟩,J,hJ,hJ'⟩ := hM
  simp only [F,max_le_iff] at hs
  obtain ⟨hs,hD,hu',h₀,h₂⟩ := hs
  have hs₀ : 4 < s := by linarith
  have hs₁ : 1 ≤ s := by linarith
  have hs₂ : s ≤ s^68 := le_self_pow₀ hs₁ (by decide)
  have h₃ := hu'.trans (show s ≤ (s^P)^2 from by
    rw [←pow_mul];exact le_self_pow₀ hs₁ (by omega))
  have hn : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun l : ℕ => (s^68)⁻¹*(l:ℝ)) atTop atTop :=
    hn.const_mul_atTop (by positivity)
  filter_upwards [hn.eventually (hA _ h₀),eventually_gt_atTop a,
    hn.eventually (eventually_ge_atTop (s^P)), hm.eventually (eventually_ge_atTop 4),
    hm.eventually (eventually_ge_atTop (d:ℝ))] with L hL hl hn' h₄ hd
  have hw' : Cell.Window c d B (s^68)⁻¹ L :=
    ⟨hb,NeZero.one_le,by positivity,Gauge.small_inv (hs₀.trans_le hs₂),
      Nat.cast_pos.mpr (by omega),h₄⟩
  obtain ⟨N₀,m,j,g,hk,hk₁,hk₂⟩ := choose_mesh hs₀ hn' hu h₃
  exact ⟨s,hs₀,hD,hM'',stack_tuned ha₁ ha h₁ hw hM' (by omega) hn' hL hw' hd
    (h₂.trans hs₂) hJ hJ',m*j,hk,hk₁,hk₂,hL _ _ _ g⟩

end Kpz.ModeExclusion.Quantum
