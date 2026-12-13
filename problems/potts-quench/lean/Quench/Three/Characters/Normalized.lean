module

public import Quench.Three.Characters.Candidate

/-!
# Leading coefficient one for every normalized character

Removing the fractional exponent isolates a series with nonnegative
integer exponents. The Gaussian representation fixes the constant
term of each series even when the original function decays.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

variable {m : ℕ} {x : ℝ}

def normalized (i : Index) (z : ℂ) := f i z / turn (rho i) z

theorem shifted_strand (hm : m < 30) (hx : x+1/24 ≤ 8) (he : x+1/24 ≤ power m 0) :
    Tendsto (fun z => strand m z / turn x z - turn (power m 0-(x+1/24)) z) ∞ᵢ (𝓝 0) := by
  refine (strand_lead hm hx (by linarith)).congr fun z => ?_
  rw [strand,eta_eq,turn_add,div_div,div_div]
  ring_nf

theorem shifted_primary (hm : m < 30) (hx : x+1/24 ≤ 8) (he : x+1/24 = power m 0) :
    Tendsto (fun z => strand m z / turn x z) ∞ᵢ (𝓝 1) := by
  have h := shifted_strand hm hx he.le
  rw [he,sub_self] at h
  simpa [turn] using h.add_const 1

theorem shifted_higher (hm : m < 30) (hx : x+1/24 ≤ 8) (he : x+1/24 < power m 0) :
    Tendsto (fun z => strand m z / turn x z) ∞ᵢ (𝓝 0) := by
  simpa only [sub_add_cancel,add_zero] using
    (shifted_strand hm hx he.le).add (turn_zero (sub_pos.mpr he))

theorem normalized_limit (i : Index) : Tendsto (normalized i) ∞ᵢ (𝓝 1) := by
  let r := rho i
  have hx : r+1/24 ≤ 8 := by unfold r;fin_cases i <;> norm_num [rho,number]
  have h₀ := fun m (hm : m < 30) => shifted_primary hm hx
  have h₁ := fun m (hm : m < 30) => shifted_higher hm hx
  change Tendsto (fun z => combine i (fun k => strand k z) / turn r z) _ _
  unfold r at *
  fin_cases i
  · have h := (((h₀ 1 (by decide) (by norm_num [rho,number,power])).sub
      (h₁ 11 (by decide) (by norm_num [rho,number,power]))).add
      (h₁ 19 (by decide) (by norm_num [rho,number,power]))).sub
      (h₁ 29 (by decide) (by norm_num [rho,number,power]))
    simpa [combine,sub_div,add_div] using h
  · have h := (((h₀ 7 (by decide) (by norm_num [rho,number,power])).sub
      (h₁ 17 (by decide) (by norm_num [rho,number,power]))).add
      (h₁ 13 (by decide) (by norm_num [rho,number,power]))).sub
      (h₁ 23 (by decide) (by norm_num [rho,number,power]))
    simpa [combine,sub_div,add_div] using h
  · have h := (h₀ 3 (by decide) (by norm_num [rho,number,power])).sub
      (h₁ 27 (by decide) (by norm_num [rho,number,power]))
    simpa [combine,sub_div] using h
  have h := (h₀ 9 (by decide) (by norm_num [rho,number,power])).sub
    (h₁ 21 (by decide) (by norm_num [rho,number,power]))
  simpa [combine,sub_div] using h

theorem normalized_axis (i : Index) :
    Tendsto (fun y : ℝ => normalized i (axis y)) atTop (𝓝 1) := by
  have hz : Tendsto axis atTop ∞ᵢ := by
    rw [tendsto_comap_iff,show im ∘ axis = id from funext axis_im]
    exact tendsto_id
  exact (normalized_limit i).comp hz

end Quench.Potts.Three.Modular
end
