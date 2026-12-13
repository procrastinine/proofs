module

public import Quench.Three.Line.Scale
public import Quench.Potts.Columns.Infinite

/-!
# Uniform finite-exterior errors for a fixed thermal arc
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

namespace Window

variable {β : ℝ} {n : ℕ}

theorem spin_sup (hv : FK.spinVariance f = 1) (i : Colour) : |f i| ≤ 2 := by
  have he := unit_spin_bound hv i
  rw [show q Colour = 3 by norm_num [q,Colour]] at he
  nlinarith [sq_abs (f i)]

theorem late {P : ℝ → Prop} (h : ∀ᶠ β : ℝ in atTop, P β) :
    ∀ᶠ M : ℕ in atTop, ∀ β : ℝ, |velocity ell*β-M| ≤ 1 → P β := by
  have hv := velocity_pos ell_pos.le ell_upper
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (velocity ell*B+1))] with M hM
  intro β hβ
  exact hB β (le_of_mul_le_mul_left (by linarith [(abs_le.mp hβ).1]) hv)

theorem block_decay (hM : 0 < M) (hβ : 0 < β) (ht : |velocity ell*β-M| ≤ 1) (j : ℕ) :
    exp (-(1/4)*(j/(velocity ell*β))) ≤ exp (-(j:ℝ)/(8*M)) := by
  have hv := velocity_pos ell_pos.le ell_upper
  have hu : velocity ell*β ≤ 2*M := by
    have hx : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith [(abs_le.mp ht).2]
  rw [exp_le_exp]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j)]

theorem margin_decay (hM : 0 < M) (hj : near M j) (hl : circumference M ≤ l) :
    exp (-((l-j:ℕ):ℝ)/(8*M)) ≤ cost M j := by
  refine le_trans ?_ ((large hM (show (1:ℝ) ≤ 4 by norm_num)).trans (central hM hj))
  rw [Real.rpow_def_of_pos (by positivity),exp_le_exp,div_le_iff₀ (by positivity)]
  have hh : (l:ℝ) - j ≤ ((l-j:ℕ):ℝ) := by
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (show l ≤ l-j+j by omega))
  linarith [margin hj hl]

theorem spatial_block (hM : 0 < M) (ht : |velocity ell*β-M| ≤ 1)
    (hA : 0 < a) (ha : a ≤ log (M:ℝ)) (hn : (n:ℝ) ≤ a * (velocity ell*β))
    (hl : circumference M ≤ l) : 2*n ≤ l := by
  have hu : velocity ell*β ≤ 2*M := by
    have hx : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith [(abs_le.mp ht).2]
  have hh := (Nat.le_ceil (64*M*log (M:ℝ))).trans
    (show (circumference M:ℝ) ≤ l by exact_mod_cast hl)
  exact_mod_cast (show (2:ℝ)*n ≤ l by
    linarith [mul_le_mul_of_nonneg_left hu hA.le, mul_le_mul_of_nonneg_left ha
      (Nat.cast_nonneg M)])

end Window

end Quench.Potts.Three.Magnetic
end
