import Kpz.Fluctuation.Convergence
import Kpz.Fluctuation.Rectangle

/-!
# Rectangular rows in the fluctuation regime

For a positive limiting width and any limiting rapidity the
coefficient of the auxiliary spin has a nonzero rescaled limit.
The trace of every gate entry also has a limit, so the prediction
theorem applies at every rectangular height.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Profile.Optical Kpz.Profile.Scatter.RectangleModule

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {a m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {s : ℕ → ℕ} {u : ℕ → ℝ} {r v : ℝ} {b : ℕ → ℤ}
  (D : ∀ N, RectangleModule (A N) d a (s N))
  (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)

structure Scaling (s : ℕ → ℕ) (u : ℕ → ℝ) (r v : ℝ) : Prop where
  width : Tendsto (fun N => (s N:ℝ)/N) atTop (𝓝 r)
  rapidity : Tendsto (fun N => u N/N) atTop (𝓝 v)
  positive : 0 < r

def radius (r v : ℝ) := Real.sqrt (v^2+(r/2)^2)

lemma Scaling.radius_pos (h : Scaling s u r v) : 0 < radius r v := by
  have hr := h.positive
  unfold radius
  positivity

lemma height_ratio (a : ℕ) : Tendsto (fun N : ℕ => (a:ℝ)/N) atTop (𝓝 0) := by
  simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero] using
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul (a:ℝ))

lemma Scaling.factor (h : Scaling s u r v) (a : ℕ) :
    Tendsto (fun N : ℕ => (N:ℂ) * (Real.sqrt (rowDenom a (s N) (u N)) : ℂ)⁻¹)
      atTop (𝓝 (radius r v : ℂ)⁻¹) := by
  have hh := (((h.width.add (height_ratio a)).div_const 2).pow 2)
  have h₀ : Tendsto (fun N : ℕ => Real.sqrt (rowDenom a (s N) (u N)) / N)
      atTop (𝓝 (radius r v)) := by
    rw [add_zero] at hh
    apply ((h.rapidity.pow 2).add hh).sqrt.congr
    intro N
    rw [← add_div,div_right_comm _ (N:ℝ) 2,div_pow,div_pow,← add_div,
      Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),rowDenom,halfWidth]
  apply (h₀.ofReal.inv₀ (Complex.ofReal_ne_zero.mpr h.radius_pos.ne')).congr
  intro N
  rw [Complex.ofReal_div,Complex.ofReal_natCast,inv_div,div_eq_mul_inv]

lemma Scaling.weak (h : Scaling s u r v) (a : ℕ) :
    Weak (fun N => coefficient a (s N) (u N)) ((radius r v:ℂ)⁻¹*Complex.I) where
  limit := ((h.factor a).mul_const Complex.I).congr fun N => by rw [coefficient,mul_assoc]
  nonzero := mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr h.radius_pos.ne')) Complex.I_ne_zero

omit [NeZero d] in
lemma Scaling.settles (h : Scaling s u r v) (a : ℕ) :
    Settles (d:=d) (fun N => equilibrium a (s N) (u N)) := by
  intro i j
  let b : ℂ := if i = j then 1 else 0
  have h₁ := ((h.factor a).mul h.rapidity.ofReal).mul_const b
  have h₂ := (h.weak a).limit.mul
    (((h.width.ofReal.const_mul (a:ℂ)).const_mul (ntr (eu j i))).sub
      (((h.width.ofReal.sub (height_ratio a).ofReal).div_const 2).mul_const b))
  refine ⟨_,(h₁.add h₂).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [equilibrium,Complex.ofReal_div,Complex.ofReal_natCast,b]
  field_simp

lemma rectangular_means (u : ℝ) {s : ℕ} (R : RectangleModule α d a s) :
    means (R.realGate S hS ha.le ha₁ u) = equilibrium a s u := by
  have hp : 0 < rowDenom a s u := positive_denom ha₁ u s
  have hz : coefficient a s u ≠ 0 := mul_ne_zero
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')) Complex.I_ne_zero
  funext i j
  rw [means,entries,rectangular_entry R hS ha₁ ha,ntr_add,ntr_smul,ntr_one,mul_one,ntr_smul,
    register_trace (rectangular_row R hS ha₁ ha u) hz,mul_zero,add_zero]

theorem rectangular_entries (h : Scaling s u r v) (hb : Located b) (i j : Fin d) :
    Strong (fun N => let U := (D N).realGate S hS ha.le ha₁ (u N)
      U.bn (entries U i j) (b N)) := by
  have hc : Settles (fun N => means ((D N).realGate S hS ha.le ha₁ (u N))) := by
    simp only [rectangular_means hS ha₁ ha]
    exact h.settles a
  exact strong_entry (h.weak a) hc (Eventually.of_forall fun N =>
    rectangular_row (D N) hS ha₁ ha (u N)) hb i j

end Kpz.Fluctuation
