module

public import Quench.Protocol.EchoComparison

/-!
# Local stability of real schedules

A setting may determine all preparation and pulse strengths and
durations continuously, with an arbitrary topology on the setting
space. The signed comparison bound supplies the common local
modulus even for varying Hilbert spaces.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open Finset

variable {Y κ : Type*} [TopologicalSpace Y] [Fintype κ]
    {c : Y → ℕ → κ → ℝ} {t : Y → ℕ → ℝ}

def controlSize (a : ℕ → κ → ℝ) (n : ℕ) :=
  (∑ i ∈ range (n+1), ‖a i‖) + ∑ i ∈ range n, ‖a (i+1)-a i‖

theorem switchBound_of_size {a : ℕ → κ → ℝ} {n : ℕ} {M : ℝ}
    (h : controlSize a n ≤ M) : SwitchBound a n M M where
  strength _ hi := (single_le_sum (f := fun j => ‖a j‖) (fun _ _ => norm_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      ((le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)).trans h)
  variation := (le_add_of_nonneg_left (sum_nonneg fun _ _ => norm_nonneg _)).trans h

theorem local_switches (hc : Continuous c) (x : Y) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x, SwitchBound (c y) n M M := by
  have he : Continuous (fun y => controlSize (c y) n) := by
    unfold controlSize
    fun_prop
  refine ⟨_,?_,((he.tendsto x).eventually_lt_const
    (show controlSize (c x) n < controlSize (c x) n + 1 by linarith)).mono
      fun y hy => switchBound_of_size hy.le⟩
  unfold controlSize
  positivity

theorem scheduleCost_self (a : ℕ → κ → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    scheduleCost a a t t n = 0 := by simp [scheduleCost,offset]

theorem echoError_small (hc : Continuous c) (ht : Continuous t) (x : Y) (K : κ → ℝ)
    (b M : ℝ) (n : ℕ) :
    Tendsto (fun y => echoError K b M M M (c y 0) (c x 0) (c y) (c x) (t y) (t x) n)
      (𝓝 x) (𝓝 0) := by
  have he : Continuous (fun y => echoError K b M M M (c y 0) (c x 0)
      (c y) (c x) (t y) (t x) n) := by
    unfold echoError scheduleCost offset elapsed
    fun_prop
  simpa only [echoError,scheduleCost_self,sub_self,norm_zero,mul_zero,Real.sqrt_zero,add_zero]
    using he.tendsto x

variable {ι : Type*} {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, InnerProductSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)]
    {ρ : ∀ i, Density (H i)} {σ : ∀ i, Y → Density (H i)}
    {X : ∀ i, κ → H i →ₗ[ℂ] H i} (hX : ∀ i j, (X i j).IsSymmetric)
    {K : κ → ℝ} {b : ℝ} {l : Filter ι}

theorem stable_echo (hc : Continuous c) (ht : Continuous t) (n : ℕ)
    (h : ∀ᶠ i in l, SourceBound (ρ i) (X i) K b)
    (hg : ∀ᶠ i in l, ∀ y, ∃ p, GibbsShift (ρ i) (σ i y) (field (X i) (c y 0)) (-1) p) :
    Stable l (fun i y => (σ i y).echo (echoUnitary (ρ i) (hX i) (c y) (t y) n)) := by
  intro x ε hε
  obtain ⟨M,_,hm⟩ := local_switches hc x n
  have hx := hm.self_of_nhds
  have he := (echoError_small hc ht x K b M n).eventually_lt_const hε
  refine ⟨_,hm.and he,?_⟩
  filter_upwards [h,hg] with i hi gi
  intro y hy
  obtain ⟨p,hp⟩ := gi y
  obtain ⟨q,hq⟩ := gi x
  exact (prepared_comparison (hX i) _ _ hi hy.1 hx
    (hy.1.strength 0 (Nat.zero_le _)) (hx.strength 0 (Nat.zero_le _)) hp hq).trans hy.2.le

end Quench.Protocol
end
