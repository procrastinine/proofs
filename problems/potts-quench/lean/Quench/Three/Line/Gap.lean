module

public import Quench.Three.WindowPressure
public import Quench.Three.Characters.SpinSelection
public import Quench.Potts.Contact.Rectangles

/-!
# A uniform spatial gap for the square transfer
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

structure IsolatedVacuum (S : RowSpectrum Colour M) : Prop where
  single : #(Modular.window S origin) = 1
  equal : ∀ i ∈ Modular.window S origin, (S.line i).square Ω₀ ell = 1
  drop : ∀ i ∉ Modular.window S origin,
    (S.line i).square Ω₀ ell ≤ exp (-(1/4:ℝ)/M)

theorem square_top (S : RowSpectrum Colour M) :
    ∃ i, (S.line i).square Ω₀ ell = 1 := by
  by_contra! hx
  have ht (i : X) := tendsto_pow_atTop_nhds_zero_of_lt_one
    ((S.line i).square_nonneg Ω₀ ell)
    (lt_of_le_of_ne ((S.line i).square_le_one Ω₀ ell_pos.le ell_upper) (hx i))
  have h : Tendsto (S.squareSize ell) atTop (𝓝 0) := by
    have hg := tendsto_finsetSum univ (fun i _ => ht i)
    rw [sum_const_zero] at hg
    exact hg
  exact zero_lt_one.not_ge (ge_of_tendsto h (.of_forall (S.squareSize_ge calibrated)))

theorem square_gap :
    ∀ᶠ M : ℕ in atTop, ∀ S : RowSpectrum Colour M, IsolatedVacuum S := by
  filter_upwards [count_eventually origin,origin_window,growth_ge,eventually_gt_atTop 0,
    Contact.base_bound (d := 1/4) (by linarith [pi_gt_three])] with M h h₁ h₂ hM h₃
  intro S
  have hx : #(Modular.window S origin) = 1 := (h S).trans count_origin
  have h₄ (i : Fin M → Colour) (hi : i ∉ Modular.window S origin) :
      (S.line i).square (ringVacuum Colour M) ell ≤ exp (-(1/4:ℝ)/M) := by
    have hp := h₃ S i (not_not.mp (mt (h₁ S i).mpr hi))
    rw [S.base_growth calibrated] at hp
    exact (le_mul_of_one_le_right ((S.line i).square_nonneg _ _) h₂).trans hp
  refine ⟨hx,?_,h₄⟩
  obtain ⟨i,hi⟩ := square_top S
  have he : i ∈ Modular.window S origin := by
    by_contra ht
    have hv := h₄ i ht
    rw [hi,one_le_exp_iff] at hv
    exact (div_neg_of_neg_of_pos (by norm_num : -(1/4:ℝ) < 0) (by positivity : (0:ℝ) < M)).not_ge hv
  obtain ⟨j,hj⟩ := card_eq_one.mp hx
  rw [hj] at he ⊢
  rw [mem_singleton] at he
  subst i
  simpa only [mem_singleton,forall_eq] using hi

end Quench.Potts.Three.Magnetic
end
