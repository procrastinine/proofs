module

public import Quench.Potts.Torus.SquarePower
public import Quench.Response.SparseGrowth

/-!
# Control of spin block moments around a record length

The power cost from the vacuum may be used twice, first to change
the periods and then, if necessary, to move beyond the record length.
The exponent in the observable block size is the sum of the vacuum
cost and the chosen record exponent.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real Filter Topology

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m j N : ℕ} {l d ζ γ B K W : ℝ} {P : Bulk l} {f : C → ℝ}

def Power (P : Bulk l) (f : C → ℝ) (ζ W : ℝ) : Prop :=
  ∀ j n : ℕ, 0 < j → j ≤ n →
    moment P f n n j ≤ W * ((n:ℝ)/j)^ζ * meanSpin P f j

variable (D : Calibrated C P)

include D

theorem has_power (hz : 0 ≤ ζ) (hd : 2*d < ζ)
    (h : Tendsto (fun n : ℕ => -(n:ℝ) * (ringVacuum C n).line.rate P) atTop (𝓝 d)) :
    ∃ W : ℝ, 0 < W ∧ ∀ f : C → ℝ, Power P f ζ W := moment_power D hz hd h

theorem Power.growth (h : Power P f ζ W) :
    Sparse.Growth (meanSpin P f) ζ W :=
  fun j n hj hn => (moment_jensen D f hj hn).trans (h j n hj hn)

theorem Power.square (h : Power P f ζ W) (hw : 0 ≤ W) (hz : 0 ≤ ζ) (hu : 0 ≤ ζ + γ)
    (hr : Sparse.Usable (meanSpin P f) γ K N) (hN : 0 < N)
    (hj : 0 < j) (hn : j ≤ n) (hb : (n:ℝ) ≤ B*N) :
    moment P f n n j ≤
      (W * B^ζ * max K (W * B^(ζ+γ))) * ((N:ℝ)/j)^(ζ+γ) * meanSpin P f N := by
  have h₁ : ((n:ℝ)/j)^ζ ≤ B^ζ * ((N:ℝ)/j)^ζ := by
    have hB : 0 < B := pos_of_mul_pos_left
      (lt_of_lt_of_le (by exact_mod_cast hj.trans_le hn) hb) (Nat.cast_nonneg _)
    rw [← Real.mul_rpow hB.le (by positivity), ← mul_div_assoc]
    exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hb (by positivity)) hz
  have h₂ := (h.growth D).extend hw (meanSpin_nonneg D f) hu hr hN hj
    ((Nat.cast_le.mpr hn).trans hb)
  refine (h j n hj hn).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left h₁ hw) h₂ (meanSpin_nonneg D f j)
    (mul_nonneg hw ((by positivity : 0 ≤ ((n:ℝ)/j)^ζ).trans h₁))).trans_eq ?_)
  rw [Real.rpow_add (show 0 < (N:ℝ)/j by positivity)]
  ring

theorem Power.rectangle (h : Power P f ζ W) (hw : 0 ≤ W) (hz : 0 ≤ ζ)
    (hu : 0 ≤ ζ + γ) (hr : Sparse.Usable (meanSpin P f) γ K N) (hN : 0 < N)
    (hj : 0 < j) (hn : j ≤ n) (hm : j ≤ m) (hb : (↑(min n m):ℝ) ≤ B*N) :
    moment P f n m j ≤
      (exp (penalty C * (max n m : ℕ) / (min n m : ℕ)) *
       (W * B^ζ * max K (W * B^(ζ+γ)))) * ((N:ℝ)/j)^(ζ+γ) * meanSpin P f N := by
  rw [mul_assoc _ _ (meanSpin _ _ _),mul_assoc]
  refine (moment_rectangle D f hj hn hm).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [← mul_assoc]
  exact h.square D hw hz hu hr hN hj (le_min hn hm) hb

theorem Power.uniform (h : Power P f ζ W) (hw : 0 ≤ W) (hz : 0 ≤ ζ)
    (hu : 0 ≤ ζ + γ) (hr : Sparse.Usable (meanSpin P f) γ K N) (hN : 0 < N)
    (hj : 0 < j) (hn : j ≤ n) (hm : j ≤ m)
    {c : ℝ} (hc : 0 < c) (hlow : c*N ≤ (↑(min n m):ℝ))
    (high : (↑(max n m):ℝ) ≤ B*N) :
    moment P f n m j ≤
      (exp (penalty C * B / c) * (W * B^ζ * max K (W * B^(ζ+γ)))) *
        ((N:ℝ)/j)^(ζ+γ) * meanSpin P f N := by
  have h₁ := (show (↑(min n m):ℝ) ≤ (↑(max n m):ℝ) by
    exact_mod_cast min_le_max).trans high
  have hb := pos_of_mul_pos_left ((show 0 < c*N by positivity).trans_le
    (hlow.trans h₁)) (Nat.cast_nonneg _)
  have hx : penalty C * (max n m:ℕ) / (min n m:ℕ) ≤ penalty C * B / c := by
    have hp := penalty_nonneg C
    have hm' := hj.trans_le (le_min hn hm)
    rw [div_le_div_iff₀ (by positivity) hc]
    calc
      _ ≤ penalty C * (B*N) * c := by gcongr
      _ = penalty C * B * (c*N) := by ring
      _ ≤ _ := by gcongr
  refine (h.rectangle D hw hz hu hr hN hj hn hm h₁).trans ?_
  have hm' := meanSpin_nonneg D f N
  have hk : 0 ≤ max K (W * B^(ζ+γ)) := le_max_of_le_right (by positivity)
  gcongr

end Quench.Potts.SpinTorus
