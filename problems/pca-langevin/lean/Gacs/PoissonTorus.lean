import Gacs.InterfaceLength
import Gacs.CrossSwitch

/-!
# A finite Poisson approximation for coherent flips on a measured torus

A classical process without any restriction on overlaps approximates
the full diagonal of the measured evolution. Its cross flips occur at
rate `2 h² / (4 m - 4)` each. The error tends to zero on the scale of
a fixed expected number of flips, even at fixed small strength.
-/

open Filter Topology

noncomputable section

namespace Gacs.Readout.Square

variable {m : ℕ} [NeZero m] {h t s : ℝ}

def clockRate (m : ℕ) (h : ℝ) := 2*h^2/(4*(m:ℝ)-4)

def randomCrosses (m : ℕ) [NeZero m] (h t : ℝ) (b : Bool) : Vec (Config (Cell m)) :=
  evolution ((spins m).model.classical (clockRate m h)) (atom (ordered m b)) t

def discrepancy (m : ℕ) [NeZero m] (h t : ℝ) (b : Bool) :=
  ∑ x, ‖readout m h t b x - randomCrosses m h t b x‖

def allowance (m : ℕ) (h t : ℝ) : ℝ :=
  let q := switchingRate m h
  4*q/m + 72*h^2/m*(q*t) + 96*(q*t)^2/m

omit [NeZero m] in
theorem r_lower (hm : 2 ≤ m) : 2*(m:ℝ) ≤ 4*(m:ℝ)-4 := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  linarith

omit [NeZero m] in
theorem r_positive (hm : 2 ≤ m) : 0 < 4*(m:ℝ)-4 := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  linarith

omit [NeZero m] in
theorem clockRate_nn (hm : 2 ≤ m) (h : ℝ) : 0 ≤ clockRate m h :=
  div_nonneg (by positivity) (r_positive hm).le

theorem randomCrosses_law (hm : 2 ≤ m) (h : ℝ) (ht : 0 ≤ t) (b : Bool) :
    Law (randomCrosses m h t b) :=
  (spins m).model.classical_law (clockRate_nn hm h) ht _

theorem readout_law (m : ℕ) [NeZero m] (h : ℝ) (ht : 0 ≤ t) (b : Bool) :
    Law (readout m h t b) := (spins m).law h ht _

omit [NeZero m] in
theorem quiet_le (hm : 2 ≤ m) (h : ℝ) :
    Model.quietCost m h (4*(m:ℝ)-4) m ≤ 72*h^2/m*switchingRate m h := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn : 0 < (m:ℝ) := by linarith
  have hr := r_positive hm
  rw [Model.quietCost,mul_comm (72*h^2/_)]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _ _ hr)
  rw [show 64*m*h^2/(m:ℝ)^2 = 64*h^2/m by field_simp,
    show 16*m*h^2/((m:ℝ)*(4*m-4)) = 16*h^2/(4*(m:ℝ)-4) by field_simp]
  have he : 16*h^2/(4*(m:ℝ)-4) ≤ 8*h^2/m := by
    rw [div_le_div_iff₀ hr hn]
    nlinarith only [mul_le_mul_of_nonneg_right (r_lower hm) (sq_nonneg h)]
  apply (add_le_add le_rfl he).trans_eq
  ring

theorem poisson (hm : 2 ≤ m) (hh : 0 < h) (hs : h ≤ 1/4)
    (ht : 0 ≤ t) (b : Bool) : discrepancy m h t b ≤ allowance m h t := by
  have hn : 0 < (m:ℝ) := by positivity
  have hk : 4*(Fintype.card (ZMod m):ℝ)*h ≤ m := by
    rw [ZMod.card]
    nlinarith
  have he := (spins m).poisson hh hn (reads hm) hk all_loss (activity m) (ordered m b) ht
  dsimp only at he
  rw [ZMod.card,perimeter_ordered,mul_zero,add_zero,size_eq] at he
  apply he.trans
  unfold allowance
  dsimp only
  apply add_le_add
  · apply add_le_add le_rfl
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (quiet_le hm h) ht
  · apply le_of_eq
    unfold rate switchingRate
    field_simp
    ring

theorem scaled_poisson (hm : 2 ≤ m) (hh : 0 < h) (hs : h ≤ 1/4)
    (hu : 0 ≤ s) (b : Bool) :
    discrepancy m h (s/switchingRate m h) b ≤ (1 + 5*s + 96*s^2)/m := by
  have hr := rate_positive hm hh
  have hn : 0 < (m:ℝ) := by positivity
  apply (poisson hm hh hs (div_nonneg hu hr.le) b).trans
  unfold allowance
  dsimp only
  rw [mul_div_cancel₀ _ hr.ne',div_mul_eq_mul_div,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ hn.le
  have h₁ : h^2 ≤ 1/16 := by nlinarith
  nlinarith [rate_le hm h,mul_le_mul_of_nonneg_right h₁ hu]

/-- The limit is uniform even for strengths with no positive lower bound
and no assumed rate of convergence to zero. -/
theorem poisson_limit (H : ℕ → ℝ) (hh : ∀ n, 0 < H n) (hs : ∀ n, H n ≤ 1/4)
    (hu : 0 ≤ s) (b : Bool) :
    Tendsto (fun n : ℕ => discrepancy (n+2) (H n) (s/switchingRate (n+2) (H n)) b)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => ((n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by change n ≤ n+2; omega) tendsto_id)
  apply squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    _ (tendsto_const_nhds.div_atTop hn (a := 1+5*s+96*s^2))
  exact Eventually.of_forall fun n => scaled_poisson (m := n+2) (by omega) (hh n) (hs n) hu b

end Gacs.Readout.Square
