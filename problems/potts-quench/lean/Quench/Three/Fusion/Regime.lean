module

public import Quench.Three.Fusion.Growth
public import Quench.Potts.FiniteSpeed

/-!
# A size and energy criterion for convergence of the fused transfers

The hypothesis refers to a growing height Y. It suffices that the
Julia estimate still controls the centre line up to that height
while the contribution from the two rectangular barriers vanishes.
A bounded scaled excitation energy implies both conditions.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion

structure Regime {ι : Type*} (β : Bulk ell) (l : Filter ι) {N : ι → ℕ}
    (L : ∀ i, Level (N i)) (Y : ι → ℝ) : Prop where
  large : Tendsto N l atTop
  height : Tendsto Y l atTop
  julia : ∀ᶠ i in l, (4*(L i).deficit β/π)*exp (π*Y i) ≤ 1/2
  decay : Tendsto (fun i => (N i : ℝ) * exp (-(10/3)*Y i)) l (𝓝 0)

namespace Regime

variable {ι κ : Type*} {β : Bulk ell} {l : Filter ι} {N : ι → ℕ}
  {L : ∀ i, Level (N i)} {Y : ι → ℝ}

theorem mono (h : Regime β l L Y) {l' : Filter ι} (hl : l' ≤ l) : Regime β l' L Y :=
  ⟨h.large.mono_left hl,h.height.mono_left hl,
    h.julia.filter_mono hl,h.decay.mono_left hl⟩

theorem comp (h : Regime β l L Y) {l' : Filter κ} {s : κ → ι} (hs : Tendsto s l' l) :
    Regime β l' (N := N ∘ s) (fun i => L (s i)) (Y ∘ s) :=
  ⟨h.large.comp hs,h.height.comp hs,hs.eventually h.julia,h.decay.comp hs⟩

theorem positive (h : Regime β l L Y) : ∀ᶠ i in l, 0 < N i :=
  h.large.eventually (eventually_gt_atTop 0)

theorem deficit_zero (h : Regime β l L Y) : Tendsto (fun i => (L i).deficit β) l (𝓝 0) := by
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (h.height.const_mul_atTop pi_pos)).const_mul (π/8)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (h.positive.mono fun i hi => (L i).deficit_nonneg β hi ell_three ell_pos.le ell_upper) ?_
  filter_upwards [h.julia] with i hi
  change (L i).deficit β ≤ π/8 * exp (-(π * Y i))
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  have hπ := pi_pos
  field_simp at hi
  linarith

theorem of_deficit (hn : Tendsto N l atTop)
    {D : ℝ} (hD : ∀ᶠ i in l, (N i : ℝ)*(L i).deficit β ≤ D) :
    ∃ Y, Regime β l L Y := by
  let K := 4*|D|+1
  have hK : 0 < K := by unfold K; positivity
  let Y := fun i => log ((N i : ℝ)/K) / π
  have hn' : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hy : Tendsto Y l atTop :=
    (tendsto_log_atTop.comp (hn'.atTop_div_const hK)).atTop_div_const pi_pos
  have hr : ∀ᶠ i in l, exp (π*Y i) = (N i : ℝ) / K := by
    filter_upwards [hn'.eventually (eventually_gt_atTop 0)] with i hi
    unfold Y
    rw [mul_div_cancel₀ _ pi_ne_zero, exp_log (by positivity)]
  refine ⟨Y,hn,hy,?_,?_⟩
  · filter_upwards [hD,hr] with i hi h
    rw [h]
    have hπ := pi_pos
    have hK' : 8*D ≤ π*K := by
      unfold K
      nlinarith [pi_gt_three, le_abs_self D, abs_nonneg D]
    field_simp
    linarith
  have ht := (tendsto_exp_atBot.comp (hy.const_mul_atTop_of_neg
    (by linarith [pi_lt_d2] : π - 10/3 < 0))).const_mul K
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hr] with i hi
  change K * exp ((π-10/3)*Y i) = _
  rw [show (π-10/3)*Y i = π*Y i + -(10/3)*Y i by ring, exp_add, hi,
    ← mul_assoc, mul_div_cancel₀ _ hK.ne']

theorem of_energy (Ω : ∀ i, Vacuum (finRotate (N i)) Colour)
    (hn : Tendsto N l atTop)
    {D : ℝ} (hD : ∀ᶠ i in l, (N i : ℝ)*((L i).energy - (Ω i).energy) ≤ D) :
    ∃ Y, Regime β l L Y := by
  refine of_deficit hn (D := clock ell * D + (q Colour - 1)/4*π) ?_
  filter_upwards [hD, hn.eventually (eventually_gt_atTop 0)] with i hi hn
  have hu := (L i).deficit_upper β (Ω i) hn ell_three ell_pos.le ell_upper
  have hn' : (0:ℝ) < N i := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left hu hn'.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hn'.ne', mul_left_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (clock_pos ell_pos.le ell_upper).le) le_rfl

end Regime

end Quench.Potts.Three.Spectral
end
