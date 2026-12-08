import Kpz.LaxChain.Step
import Kpz.Asymp

/-!
# Attainable exponents and lem:seed

`Attainable c h`: for every `h' > h` there is `W₀` such that at every good fibre (`LFibre` with
constants `c`) and every real `W ≥ W₀` there is a product `G` of Fejér averages, all of whose
factors have `s ≥ s₀`, with `‖G(k)x_k‖² ≤ W⁻¹` and `B(G) ≤ W^{h'}` (the definition before lem:seed). The threshold
`W₀` is uniform over the fibres; the product may depend on the fibre (the manuscript's product
does not, which is stronger and not needed). lem:seed: `h = 3` is attainable; the
one-row bound is `‖F_{s,s}(k)x_k‖² ≤ (ι + 2A/(1-ρ) + 2AC_fr)/s`.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Real MeasureTheory Set Filter
open scoped InnerProductSpace ENNReal

namespace Kpz.LaxChain

open Kpz.CurrentBound

/-- Attainable exponents (the definition before lem:seed), at the level of good fibres, uniformly. -/
def Attainable (c : LConsts) (h : ℝ) : Prop :=
  ∀ h' > h, ∃ W₀ : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (k : ℝ) (I S : Measure ℝ) (F : LFibre c H k I S), I univ = ENNReal.ofReal c.ι →
    ∀ W : ℝ, W₀ ≤ W →
    ∃ G : List (ℕ × ℕ), c.LValid G ∧ ‖prodOp F.T G F.x‖ ^ 2 ≤ W⁻¹ ∧ (cost G : ℝ) ≤ W ^ h'

lemma Attainable.mono {c : LConsts} {h h₂ : ℝ} (hat : Attainable c h) (hh : h ≤ h₂) :
    Attainable c h₂ := fun h' hh' => hat h' (lt_of_le_of_lt hh hh')

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace LFibre

variable {c : LConsts} {k : ℝ} {I S : Measure ℝ} (F : LFibre c H k I S)

/-- The one-row bound of the proof of prop:one-row / lem:seed:
`‖F_{s,s}(k)x_k‖² ≤ A₀/s` for `s ≥ s₀`, with `A₀ = ι + 2A/(1-ρ) + 2AC_fr`. -/
theorem seed_bound (hI : I univ = ENNReal.ofReal c.ι) (s : ℕ) (hs0 : c.s0 ≤ s) :
    ‖prodOp F.T [(s, s)] F.x‖ ^ 2 ≤ (c.ι + 2 * c.A / (1 - c.ρ) + 2 * c.A * c.Cfr) / s := by
  have hs : 1 ≤ s := c.one_le_s0.trans hs0
  have hρ0 := c.ρ_nonneg
  have hρ1 := c.ρ_lt_one
  have hA := c.A_pos
  have hCf := c.Cfr_nonneg
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hprod : prodOp F.T [(s, s)] F.x = fejer (F.T s) s F.x := by simp [prodOp]
  rw [hprod]
  have hfe := fejer_bound (F.T s) (F.T_norm s hs) F.x s hs
  rw [F.norm_x_sq hI] at hfe
  have hsum : ∑ n ∈ Finset.Ico 1 s, ‖⟪F.x, (F.T s ^ n) F.x⟫_ℂ‖
      ≤ c.A / (1 - c.ρ) + c.A * c.Cfr := by
    calc ∑ n ∈ Finset.Ico 1 s, ‖⟪F.x, (F.T s ^ n) F.x⟫_ℂ‖
        ≤ ∑ n ∈ Finset.Ico 1 s, (c.A * c.ρ ^ n + c.A * (c.Cfr / (s : ℝ))) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hn1, hns⟩ := Finset.mem_Ico.mp hn
          refine (F.one_row s n hs0 hn1).trans ?_
          have hα := c.alpha_le s n hs
          have : c.Cfr * (n : ℝ) / (s : ℝ) ^ 2 ≤ c.Cfr / (s : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (n : ℝ) ≤ s := by exact_mod_cast hns.le
            have : c.Cfr * (n : ℝ) ≤ c.Cfr * s := mul_le_mul_of_nonneg_left this hCf
            nlinarith
          have := mul_le_mul_of_nonneg_left (hα.trans this) hA.le
          linarith
      _ = c.A * ∑ n ∈ Finset.Ico 1 s, c.ρ ^ n + ((s : ℝ) - 1) * (c.A * c.Cfr / (s : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, Nat.cast_sub hs]
          push_cast; ring
      _ ≤ c.A * (1 / (1 - c.ρ)) + c.A * c.Cfr := by
          have hg : ∑ n ∈ Finset.Ico 1 s, c.ρ ^ n ≤ 1 / (1 - c.ρ) := by
            calc ∑ n ∈ Finset.Ico 1 s, c.ρ ^ n ≤ c.ρ ^ 1 / (1 - c.ρ) :=
                  geom_sum_Ico_le_of_lt_one hρ0 hρ1
              _ ≤ 1 / (1 - c.ρ) := by
                  exact div_le_div_of_nonneg_right (by simpa using hρ1.le) (by linarith)
          have h2 : ((s : ℝ) - 1) * (c.A * c.Cfr / (s : ℝ)) ≤ c.A * c.Cfr := by
            have : 0 ≤ c.A * c.Cfr := by positivity
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
          have h1 := mul_le_mul_of_nonneg_left hg hA.le
          linarith
      _ = c.A / (1 - c.ρ) + c.A * c.Cfr := by ring
  have hs0' : (0 : ℝ) < s := by linarith
  calc ‖fejer (F.T s) s F.x‖ ^ 2
      ≤ (s : ℝ)⁻¹ * c.ι + 2 * (s : ℝ)⁻¹ * ∑ n ∈ Finset.Ico 1 s, ‖⟪F.x, (F.T s ^ n) F.x⟫_ℂ‖ := hfe
    _ ≤ (s : ℝ)⁻¹ * c.ι + 2 * (s : ℝ)⁻¹ * (c.A / (1 - c.ρ) + c.A * c.Cfr) := by gcongr
    _ = (c.ι + 2 * c.A / (1 - c.ρ) + 2 * c.A * c.Cfr) / s := by field_simp <;> ring

end LFibre

/-- **lem:seed**: `h = 3` is attainable. -/
theorem seed (c : LConsts) : Attainable c 3 := by
  intro h' hh'
  have hρ1 := c.ρ_lt_one
  set A₀ : ℝ := c.ι + 2 * c.A / (1 - c.ρ) + 2 * c.A * c.Cfr with hA₀
  have hA₀pos : 0 < A₀ := by
    have : 0 < 1 - c.ρ := by linarith
    have := c.ι_pos; have := c.A_pos; have := c.Cfr_nonneg
    positivity
  set M : ℝ := ((max c.s0 1 : ℕ) : ℝ) with hM
  have hM1 : (1 : ℝ) ≤ M := by simp [hM]
  set K : ℝ := M + A₀ + 1
  have hev := ev_rpow_le (K ^ 3) (show (3 : ℝ) < h' from hh') one_pos
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.mp hev
  refine ⟨max W₁ 1, ?_⟩
  intro H _ _ _ k I S F hI W hW
  have hW1 : 1 ≤ W := le_of_max_le_right hW
  have hWW : W₁ ≤ W := le_of_max_le_left hW
  set s : ℕ := max (max c.s0 1) ⌈A₀ * W⌉₊ with hs_def
  have hs1 : 1 ≤ s := le_max_of_le_left (le_max_right _ _)
  have hss0 : c.s0 ≤ s := le_max_of_le_left (le_max_left _ _)
  have hsA : A₀ * W ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hsK : (s : ℝ) ≤ K * W := by
    have h1 : (s : ℝ) ≤ M + (A₀ * W + 1) := by
      rw [hs_def, Nat.cast_max]
      apply max_le
      · have : (0 : ℝ) ≤ A₀ * W + 1 := by positivity
        rw [hM]; linarith
      · have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ A₀ * W)
        linarith
    calc (s : ℝ) ≤ M + (A₀ * W + 1) := h1
      _ ≤ M * W + (A₀ * W + W) := by nlinarith
      _ = K * W := by ring
  refine ⟨[(s, s)], ?_, ?_, ?_⟩
  · intro p hp; simp at hp; subst hp; exact ⟨hss0, hs1⟩
  · refine (F.seed_bound hI s hss0).trans ?_
    rw [← hA₀, div_le_iff₀ (by exact_mod_cast hs1), inv_mul_eq_div, le_div_iff₀ (by linarith)]
    linarith
  · simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    push_cast
    have hW0 : 0 < W := by linarith
    have h1 : (s : ℝ) * (s : ℝ) ^ 2 ≤ (K * W) ^ 3 := by
      have : (s : ℝ) ^ 3 ≤ (K * W) ^ 3 := by gcongr
      nlinarith
    have h2 := hW₁ W hWW
    rw [one_mul] at h2
    calc (s : ℝ) * (s : ℝ) ^ 2 ≤ (K * W) ^ 3 := h1
      _ = K ^ 3 * W ^ (3 : ℝ) := by rw [mul_pow]; norm_cast
      _ ≤ W ^ h' := h2

end Kpz.LaxChain
