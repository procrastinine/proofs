module

public import Quench.Three.Characters.ThetaProduct
public import Quench.Three.Characters.ThetaInversion

/-!
# Leading terms of the four three-state characters
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

theorem strand_small {m : ℕ} (h : 3 ≤ m) (hm : m < 30) :
    Tendsto (strand m) ∞ᵢ (𝓝 0) := by
  have hp : 0 < power m 0 - 1/24 := by
    have ha : 3 ≤ (m:ℝ) := by exact_mod_cast h
    unfold power
    push_cast
    nlinarith
  simpa only [sub_add_cancel,add_zero] using (strand_error hm).add (turn_zero hp)

theorem f_lead (i : Index) :
    Tendsto (fun z => f i z - exp (2*π*I*(rho i:ℂ)*z)) ∞ᵢ (𝓝 0) := by
  change Tendsto (fun z => f i z - turn (rho i) z) _ _
  fin_cases i
  · have h := (((strand_error (show 1 < 30 by decide)).sub (strand_small
      (show 3 ≤ 11 by decide) (by decide))).add (strand_small
      (show 3 ≤ 19 by decide) (by decide))).sub (strand_small (show 3 ≤ 29 by decide) (by decide))
    rw [sub_zero,add_zero,sub_zero] at h
    exact h.congr fun z => by
      norm_num [f,combine,rho,number,power]
      ring
  · have h := (((strand_error (show 7 < 30 by decide)).sub (strand_small
      (show 3 ≤ 17 by decide) (by decide))).add (strand_small
      (show 3 ≤ 13 by decide) (by decide))).sub (strand_small (show 3 ≤ 23 by decide) (by decide))
    rw [sub_zero,add_zero,sub_zero] at h
    exact h.congr fun z => by
      norm_num [f,combine,rho,number,power]
      ring
  · have h := (strand_error (show 3 < 30 by decide)).sub
      (strand_small (show 3 ≤ 27 by decide) (by decide))
    rw [sub_zero] at h
    exact h.congr fun z => by
      norm_num [f,combine,rho,number,power]
      ring
  have h := (strand_error (show 9 < 30 by decide)).sub
    (strand_small (show 3 ≤ 21 by decide) (by decide))
  rw [sub_zero] at h
  exact h.congr fun z => by
    norm_num [f,combine,rho,number,power]
    ring

end Quench.Potts.Three.Modular
end
