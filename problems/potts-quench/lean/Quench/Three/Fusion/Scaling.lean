module

public import Quench.Three.Fusion.Closed
public import Quench.Potts.RowScale

/-!
# Scaled rates and momenta on a sequence of three-state rings

The endpoint deficit differs from the rate by an explicit inverse
length correction. A bounded scaled rate therefore implies both the
height criterion for compactness and the cubic error criterion for
the normalized physical row.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion Real

variable {n : ℕ} {β : Bulk ell}

namespace Level

variable (L : Level n)

theorem deficit_rate (β : Bulk ell) (hn : 0 < n) :
    n * L.deficit β = π/2 * (n * L.rate β + 1) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hq : q Colour = 3 := by norm_num [q,Colour]
  rw [RowLine.deficit,hq,RowLine.rate]
  field_simp [pi_ne_zero]
  ring

theorem scaled_small (β : Bulk ell) (hn : 0 < n) :
    n * L.small β ≤ n * L.rate β + 2 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [RowLine.small,mul_add,mul_div_cancel₀ _ hn']
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (min_le_left _ _) (Nat.cast_nonneg _))).trans_eq ?_
  rw [← mul_div_assoc, mul_left_comm, L.deficit_rate β hn]
  field_simp [pi_ne_zero]
  ring

theorem B_twice (β : Bulk ell) (t : ℂ) : L.B β t ^ 2 = L.twice β (t+1/2) := by
  rw [L.B_reduced β,RowLine.twice,L.bare_reduced β,mul_pow,mul_pow,L.phase_sq,mul_pow,
    mul_assoc]

end Level

structure Scaling {ι : Type*} (β : Bulk ell) (l : Filter ι) {N : ι → ℕ}
    (L : ∀ i, Level (N i)) (r p : ℝ) : Prop where
  wide : β.Wide
  large : Tendsto N l atTop
  rate : Tendsto (fun i => (N i : ℝ) * (L i).rate β) l (𝓝 r)
  momentum : Tendsto (fun i => (N i : ℝ) * (L i).momentum) l (𝓝 p)

namespace Scaling

variable {ι κ : Type*} {l : Filter ι} {N : ι → ℕ} {L : ∀ i, Level (N i)}
  {r p : ℝ} (h : Scaling β l L r p)

include h

theorem comp {l' : Filter κ} {s : κ → ι} (hs : Tendsto s l' l) :
    Scaling β l' (N := N ∘ s) (fun i => L (s i)) r p :=
  ⟨h.wide,h.large.comp hs,h.rate.comp hs,h.momentum.comp hs⟩

theorem positive : ∀ᶠ i in l, 0 < N i := h.large.eventually (eventually_gt_atTop 0)

theorem real_large : Tendsto (fun i => (N i : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp h.large

theorem rate_bound : ∀ᶠ i in l, (N i : ℝ) * (L i).rate β ≤ |r|+1 :=
  h.rate.eventually (gt_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _))) |>.mono
    fun _ hi => le_of_lt hi

theorem regime : ∃ Y, Regime β l L Y := by
  refine Regime.of_deficit h.large (D := π/2 * (|r|+2)) ?_
  filter_upwards [h.positive,h.rate_bound] with i hn hi
  rw [(L i).deficit_rate β hn]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem small : ∀ᶠ i in l, (L i).small β ≤ (|r|+3)/(N i:ℝ) := by
  filter_upwards [h.positive,h.rate_bound] with i hn hi
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact ((L i).scaled_small β hn).trans (by linarith)

theorem rate_zero : Tendsto (fun i => (L i).rate β) l (𝓝 0) := by
  refine (h.rate.div_atTop h.real_large).congr' ?_
  filter_upwards [h.positive] with i hn
  exact mul_div_cancel_left₀ _ (by positivity)

theorem momentum_zero : Tendsto (fun i => (L i).momentum) l (𝓝 0) := by
  refine (h.momentum.div_atTop h.real_large).congr' ?_
  filter_upwards [h.positive] with i hn
  exact mul_div_cancel_left₀ _ (by positivity)

end Scaling

end Quench.Potts.Three.Spectral
end
