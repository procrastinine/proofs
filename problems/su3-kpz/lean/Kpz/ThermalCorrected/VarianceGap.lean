import Kpz.ThermalCorrected.WeightQuotient

/-!
# The absolute gap from one-cell spin variance

In units of the spectral parameter the variance is multiplied by
four. The difference between its signed expansion and the exact
one-step weight includes all components with more than one cell.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

open Kpz.Setting

variable {p : I → ℂ} {l : I → ℤ} {A B C D k : ℝ}

variable {q : J → ℂ} {m : J → ℕ} {w V : J → ℝ} {s θ a u K : ℝ}

/-- The scalar transfer $q$ is compared coefficient by coefficient
to the free cells. Extending their weights by zero allows the same
index type for all connected components. -/
theorem variance_gap (hs : 1 ≤ s)
    (hw : ∀ j, 0 ≤ w j) (hm : HasSum w 1)
    (hv : HasSum (fun j => w j * V j) (2*θ))
    (hk : HasSum (fun j => w j * (V j)^2) K)
    (hr : Summable (fun j => ‖q j - ((w j * (1-a^2/s^2*V j):ℝ):ℂ)‖))
    (he : (∑' j, ‖q j - ((w j * (1-a^2/s^2*V j):ℝ):ℂ)‖) ≤ (C*a^3+D/s)/s^2)
    (hl : Summable (fun j => ‖q j‖ * (m j:ℝ)))
    (hb : (∑' j, ‖q j‖ * (m j:ℝ)) ≤ D)
    (hsmall : K*a^4/(2*s^2) + (C*a^3 + D/s) ≤ θ*a^2) :
    Delayed q (fun j => (m j:ℤ)) (1-θ*a^2/s^2) D ∧
      ‖(1-∑' j, q j)-((2*(θ*a^2/s^2):ℝ):ℂ)‖ ≤ (C*a^3+D/s)/s^2 := by
  have hs₀ := zero_lt_one.trans_le hs
  obtain ⟨hq,hg,hE⟩ := absolute_gap (f:=q) (x:=a^2/s^2) hw hm hv hk hr.hasSum
  have h₀ : a^2/s^2*(2*θ) = 2*(θ*a^2/s^2) := by ring
  rw [h₀] at hg hE
  refine ⟨⟨hq,?_,hg.trans ?_,?_⟩,?_⟩
  · simpa only [Int.natAbs_natCast] using! hl
  · have hb₁ := div_le_div_of_nonneg_right hsmall (sq_nonneg s)
    rw [add_div,show (K*a^4/(2*s^2))/s^2 = (a^2/s^2)^2/2*K by ring] at hb₁
    linarith only [hb₁,he]
  · simpa only [Int.natAbs_natCast] using! hb
  · rw [Complex.ofReal_sub,Complex.ofReal_one,norm_sub_rev] at hE
    rw [show 1 - (∑' j, q j) - ((2*(θ*a^2/s^2):ℝ):ℂ) =
      1 - ((2*(θ*a^2/s^2):ℝ):ℂ) - ∑' j, q j by abel]
    exact hE.trans he

end Kpz.ThermalTransport.FiniteRow.Renewal
