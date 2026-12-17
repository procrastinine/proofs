import Kpz.ThermalTransport.BlockRow
import Kpz.ThermalTransport.BlockPowers

/-!
# The mixed estimate from local scattering

The restricted current window can be paired against every local
observable of the allowed support. No operator norm is required for
this estimate. The norm of the whole modulated test remains on its
right-hand side.
-/

noncomputable section
open Matrix Filter Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.GibbsLimit
open Auxiliary PhysicalCut

variable {d P : ℕ} [NeZero d] {η : Bond d} {β K F : ℝ}
    {g : GibbsLimit η β} {q : One d}

theorem windows_of_blocks
    (H : ℕ → g.PhysicalCut q) (hK : 0 < K) (P : ℕ)
    (hf : ∃ B C D θ : ℝ, ∃ p e : ℕ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, (H s).BlockRow B C D θ p e s) :
    ∃ E : ℕ, ∀ᶠ U : ℕ in atTop, ∀ s t m : ℕ, 1 ≤ t → t ≤ s → s ≤ U → 1 ≤ m →
      loss 1 E U ≤ m → loss 1 E U * t ≤ s → loss 1 E U * (m:ℝ)^E ≤ s →
      ∀ y : Loc d, Supported y (t^2) → ∀ x : ℝ,
        ‖g.restrictedWindow y (((H s).T^m) (g.normalizedCurrent q)) x (t^2)
          (g.cutoff K P U (2*t^2) (m*s^2))‖ ≤
        loss 1 E U * (m:ℝ)^E * ‖g.equilibrium.wave (g.form.embed y) x (t^2)‖ / (t:ℝ)^2 := by
  obtain ⟨B,C,D,θ,p,e,hB,hC,hD,hθ,hθ',hf⟩ := hf
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.mp hf
  obtain ⟨E,hE⟩ := g.uniform_powers q hK P hC hD p e hB
  obtain ⟨S⟩ := scale_exists η β
  obtain ⟨z,z',hz,hz',hr⟩ := Renewal.simultaneous S
  refine ⟨E,?_⟩
  filter_upwards [hE,hr,blockWidth_small,blockWidth_large s₀,blockWidth_large 3,
    blockWidth_decay hθ hθ',blockWidth_pow (by norm_num : (1:ℝ) < 2) 10,
    eventually_ge_atTop 11] with U hu hr' hw h₀ h₃ h₄ h₅ hU
  intro s t m ht ht' hs hm h₁ h₂ h₆ y hy x
  obtain ⟨h₇,h₈,h₉⟩ := hu
  obtain ⟨h₁₀,h₁₁,h₁₂⟩ := h₉ m hm
  have hkm : blockWidth U ≤ m := (Nat.cast_le (α := ℝ)).mp (h₇.trans h₁)
  have hms : m ≤ s := (Nat.cast_le (α := ℝ)).mp (h₁₀.trans h₆)
  obtain ⟨α,_,_,_,R,T,hr₀,hf',hab,ha,hd⟩ := hs₀ s (h₀.trans (hkm.trans hms))
  have hb : (m:ℝ)*T.B ≤ B := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hms) (T.local_term 0 false).nonneg).trans hab
  have hi' := insideSize_bound hC ht h₈ h₂
  have hlen := nearLength_le hU (ht'.trans hs) hw
  have hest := g.stack_estimate S T hr₀ ha hd hC hD hθ h₃ hkm hi' (h₁₁.trans h₆)
    hb hz hz' (smallError_nonneg U) (hr'.1 _ hlen) hr'.2
    (g.cutoff K P U (2*t^2) (m*s^2)) hy x
  have hwin := hest.window (C := H) T s hf' (by positivity)
  have hδ : ((2:ℝ)^blockWidth U)⁻¹ ≤ smallError U :=
    inv_anti₀ (by positivity : 0 < (U:ℝ)^10) h₅
  have hcost := (g.stackFactor_bound q K P e m hU hw ht ht' hs hδ h₄ hC hD
    (T.local_term 0 false).nonneg hab).trans h₁₂
  rw [add_zero,Nat.cast_pow] at hwin
  exact hwin.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcost
    (norm_nonneg _)) (sq_nonneg _))

theorem finite_of_blocks
    (H : ℕ → g.PhysicalCut q) (hK : 0 < K) (P : ℕ)
    (hf : ∃ B C D θ : ℝ, ∃ p e : ℕ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, (H s).BlockRow B C D θ p e s) :
    ∃ E : ℕ, ∀ᶠ U : ℕ in atTop, ∀ S : Set (Loc d), ∀ A : ℝ,
      FiniteEstimate H S A K P (loss 1 E U) E U := by
  obtain ⟨E,hE⟩ := windows_of_blocks H hK P hf
  refine ⟨E,?_⟩
  filter_upwards [hE] with U hu
  intro S A s t m ht ht' hs hm _ h₁ h₂ h₃ y _ hy x
  exact (hu s t m ht ht' hs hm h₁ h₂ h₃ y hy.support x).trans
    (le_add_of_nonneg_right (by positivity))

theorem physicalPackets_of_blocks
    (H : ℕ → g.PhysicalCut q) (hK : 0 < K)
    (hR : ∀ s, 1 ≤ s → (H s).RegisterBound Set.univ K P s)
    (hm : ∀ s t, 1 ≤ s → 1 ≤ t → Commute (H s).T (H t).T)
    (hb : ∀ k s, 1 ≤ s → ∀ᶠ W in atTop,
      ‖g.equilibrium.packet k W (H s).b‖ ≤ F * (s:ℝ)^2)
    (hf : ∃ B C D θ : ℝ, ∃ p e : ℕ, 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ᶠ s : ℕ in atTop, (H s).BlockRow B C D θ p e s) :
    g.PhysicalPackets q := by
  obtain ⟨E,hE⟩ := finite_of_blocks H hK P hf
  exact physicalPackets_of_finite hK hR averageClosed_univ (g.testCurrent_bound _) (Set.mem_univ _)
    hm hb (le_refl 1) (hE.mono fun _ h => h _ _)

end Kpz.ThermalTransport.GibbsLimit
