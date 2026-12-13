module

public import Squeezing.GraphEnergyClippedPaths
public import Squeezing.GraphEnergyClippedState

@[expose] public section

/-!
# A uniform trace estimate for summable power laws

A displacement in a box of side m has weight bounded below by a
constant times m to the negative power. Averaging its symbol over the
box gives a comparison exponent equal to the power minus the dimension.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
namespace Walk
variable (p : Walk Γ)
open Torus (Point cube cube_card weight mass fastConstant)
variable {d L m N : ℕ} [NeZero L] {α : ℝ}


def power (hd : 0 < d) (hL : 2 ≤ L) (ha : 0 ≤ α) : Walk (Point d L) where
  w x := weight α x / mass d L α
  nonneg x := div_nonneg (Torus.weight_nonneg _ _) (Torus.mass_pos hd hL ha).le
  zero := by simp [Torus.weight_zero]
  total := by rw [←sum_div,←show mass d L α = ∑ x : Point d L, weight α x from rfl,
    div_self (Torus.mass_pos hd hL ha).ne']

theorem power_matrix (q : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (ha : 0 ≤ α) :
    (power hd hL ha).matrix q = Torus.profile q α := by
  ext i j
  rw [matrix_apply,Torus.profile_apply,←neg_sub (q j) (q i),Torus.weight_neg]
  rfl

def powerFactor (d : ℕ) (α : ℝ) := (d:ℝ)^α*fastConstant d α

theorem powerFactor_pos (hd : 0 < d) (ha : (d:ℝ) < α) : 0 < powerFactor d α :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Torus.fast_pos ha)

theorem power_step (hd : 0 < d) (hL : 2 ≤ L) (ha : 0 ≤ α) (hs : (d:ℝ) < α)
    (k : Mode (Point d L)) {x : Point d L} (hx : x ∈ cube d L m) :
    step x k ≤ ((m:ℝ)^d*(powerFactor d α*(m:ℝ)^(α-d))) *
      ((power hd hL ha).w x * step x k) := by
  by_cases hu : x = 0
  · simp [hu,zero_step]
  have hm : (0:ℝ) < m := by
    have hx' := (Torus.radius_lower hu).trans (Torus.cube_radius hx)
    by_contra! h
    linarith only [hx',mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) d) h]
  have he : (m:ℝ)^d*(powerFactor d α*(m:ℝ)^(α-d)) =
      ((d:ℝ)*m)^α*fastConstant d α := by
    rw [powerFactor,Real.mul_rpow (by positivity) hm.le,
      Real.rpow_sub hm,Real.rpow_natCast]
    field_simp
  rw [he,←mul_assoc]
  refine le_mul_of_one_le_left (step_nonneg x k) ?_
  change 1 ≤ _ * (weight α x / mass d L α)
  rw [weight,ite_eq_right hu,Real.rpow_neg (zero_le_one.trans (Torus.radius_lower hu)),
    ←mul_div_assoc,le_div_iff₀ (Torus.mass_pos hd hL ha),one_mul]
  refine (Torus.mass_fast L hs).trans ?_
  have ht := Real.rpow_le_rpow ((show (0:ℝ) ≤ 1 by norm_num).trans (Torus.radius_lower hu))
    (Torus.cube_radius hx) ha
  rw [←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le
    (Torus.radius_lower hu)) _),mul_comm (fastConstant d α)]
  exact mul_le_mul_of_nonneg_right ht (Torus.fast_pos hs).le

theorem power_boxes (hd : 0 < d) (hL : 2 ≤ L) (ha : 0 ≤ α) (hs : (d:ℝ) < α) :
    (power hd hL ha).Boxes d L (powerFactor d α) (α-d) := by
  apply boxes_of_cube _ (powerFactor_pos hd hs) (sub_nonneg.mpr hs.le)
  intro m _hm _hl k
  refine (sum_le_sum fun x hx => power_step hd hL ha hs k hx).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => mul_nonneg ((power hd hL ha).nonneg _) (step_nonneg _ _)))
    (mul_nonneg (by positivity) (mul_nonneg (powerFactor_pos hd hs).le (by positivity)))

def powerCost (d : ℕ) (α : ℝ) := boxCost d (powerFactor d α) (α-d)

theorem power_trace (hd : 0 < d) (hL : 2 ≤ L) (ha : 0 ≤ α) (hs : (d:ℝ) < α)
    (ht : α < 2*d) (hμ : 0 ≤ μ) :
    (power hd hL ha).trace μ ≤ powerCost d α * volume (Point d L) :=
  boxes_trace _ (power_boxes hd hL ha hs) (by linarith only [ht]) hμ

end Walk


end Squeezing.GraphEnergy.Clipped
