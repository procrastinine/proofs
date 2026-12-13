module

public import Kpz.Profile.WaveStationarySeparation

/-!
# Ruling out a dilation of the stationary two-point height
-/

@[expose] public section

noncomputable section

open Set Filter Real Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.Schur.Rectangle Kpz.Profile.Schur.ComplexKernel Kpz.Profile.Painleve

/-- The stationary height with scale b is x ↦ b H(x/b). Compare at the
origin and at one fixed multiple of the proposed width. -/
def HeightGap (g : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → δ < |g 0-b*stationaryHeight 0| +
    |g (b*testPoint)-b*stationaryHeight testPoint|

theorem HeightGap.no_fit {g : ℝ → ℝ} {δ : ℝ} (hg : HeightGap g δ) (hd : 0 ≤ δ)
    (b : ℝ) (hb : 0 < b) : ¬ ∀ x, g x = b*stationaryHeight (x/b) := by
  intro he
  have hh := hg b hb
  rw [he 0,he (b*testPoint),zero_div,mul_div_cancel_left₀ _ hb.ne'] at hh
  simpa using (lt_of_le_of_lt hd hh)

def CloseToColour (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1.8, |g x - colour x| ≤ 0.00155

theorem CloseToColour.gap {g : ℝ → ℝ} (hg : CloseToColour g) :
    HeightGap g 0.0001467 :=
  stationary_gap_of_close colour_slope colour_secant hg

/-- Control on a compact interval suffices even if the proposed width
depends on the time and the chain length. -/
theorem CloseToColour.stable {g f : ℝ → ℝ} (hg : CloseToColour g)
    (he : ∀ x ∈ Icc (0:ℝ) 1.8, |f x-g x| ≤ 1/10^7) : HeightGap f 0.0001465 := by
  let r := fun x => if x ∈ Icc (0:ℝ) 1.8 then g x else f x
  have hr : CloseToColour r := fun x hx => by simpa only [r,ite_eq_left hx] using hg x hx
  have ht (x y : ℝ) : |r x-y| ≤ 1/10^7 + |f x-y| := by
    refine (abs_sub_le (r x) (f x) y).trans (add_le_add ?_ le_rfl)
    by_cases hx : x ∈ Icc (0:ℝ) 1.8
    · simpa only [r,ite_eq_left hx,abs_sub_comm] using he x hx
    · simp only [r,ite_eq_right hx,sub_self,abs_zero]
      norm_num
  intro b hb
  linarith only [hr.gap b hb,ht 0 (b*stationaryHeight 0),
    ht (b*testPoint) (b*stationaryHeight testPoint)]

theorem CloseToColour.of_measurement {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)]
    {D : ∀ d, Cut (S d)} {d : ℕ} (he : Effective D measurement) (hd : Large d) :
    CloseToColour (fun x => (D d).limitNorm x^2) := by
  intro x hx
  apply he.root hd hx (colour_limit hx) (colour_nonneg hx)
  linarith only [colour_slope 0 (by norm_num) x hx hx.1,hx.2,origin.2]

end Kpz.Headline
