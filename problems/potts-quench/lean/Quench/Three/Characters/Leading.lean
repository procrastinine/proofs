module

public import Quench.Three.Characters.Translation

/-!
# Extracting the only possible growing term at the cusp

Any convergent series whose exponents are positive apart from the
vacuum exponent admits a unique such term. This remains true when
several labels have that exponent.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

variable {F G : ℂ → ℂ} {a b : ℂ}

def principal (z : ℂ) := turn (rho 0) z

def Lead (F : ℂ → ℂ) (a : ℂ) := Tendsto (fun z => F z - a*principal z) ∞ᵢ (𝓝 0)

theorem Lead.of_decay (h : Tendsto F ∞ᵢ (𝓝 0)) : Lead F 0 := by simpa [Lead] using h

theorem Lead.decay (h : Lead F 0) : Tendsto F ∞ᵢ (𝓝 0) := by simpa [Lead] using h

theorem Lead.add (h : Lead F a) (k : Lead G b) : Lead (fun z => F z+G z) (a+b) := by
  have he := Tendsto.add h k
  rw [add_zero] at he
  exact he.congr fun z => by ring

theorem Lead.sub (h : Lead F a) (k : Lead G b) : Lead (fun z => F z-G z) (a-b) := by
  have he := Tendsto.sub h k
  rw [sub_zero] at he
  exact he.congr fun z => by ring

theorem Lead.mul (h : Lead F a) (c : ℂ) : Lead (fun z => c*F z) (c*a) := by
  have he := Tendsto.const_mul c h
  rw [mul_zero] at he
  exact he.congr fun z => by ring

theorem Lead.congr (h : Lead F a) (he : F =ᶠ[∞ᵢ] G) : Lead G a := by
  exact Tendsto.congr' (he.mono fun z hz => by rw [hz]) h

theorem Lead.unique (h : Lead F a) (k : Lead F b) : a = b := by
  have he := h.sub k
  have ht := (show Tendsto (fun z => (a-b)*principal z) ∞ᵢ (𝓝 0) by
    simpa [Lead] using Tendsto.neg he).norm
  have hz : Tendsto axis atTop ∞ᵢ := by
    rw [tendsto_comap_iff]
    rw [show im ∘ axis = id from funext axis_im]
    exact tendsto_id
  rw [norm_zero] at ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (ge_of_tendsto (ht.comp hz) ?_) (norm_nonneg _)
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [Function.comp_apply,norm_mul,principal,turn_norm,axis_im]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr
    (by norm_num [rho,number];positivity))

theorem Lead.shift (h : Lead F a) : Lead (fun z => F (z+1)) (phases.z 0*a) := by
  have ht : Tendsto (fun z : ℂ => z+1) ∞ᵢ ∞ᵢ := by
    rw [tendsto_comap_iff]
    simpa [Function.comp_def] using (tendsto_comap : Tendsto im ∞ᵢ atTop)
  refine (Tendsto.comp h ht).congr fun z => ?_
  have hp : principal (z+1) = phases.z 0 * principal z := by
    simpa [principal] using turn_shift 0 0 z
  rw [Function.comp_apply,hp]
  ring

theorem Lead.eigen {i : Index} (h : Lead F a) (hi : i ≠ 0)
    (he : ∀ z : ℂ, 0 < z.im → F (z+1) = phases.z i * F z) : a = 0 := by
  have hh := h.shift.congr (G := fun z => phases.z i*F z)
    (((tendsto_comap : Tendsto im ∞ᵢ atTop).eventually (eventually_gt_atTop 0)).mono he)
  exact (mul_eq_zero.mp (by rw [sub_mul,sub_eq_zero];exact hh.unique (h.mul _)
    : (phases.z 0-phases.z i)*a = 0)).resolve_left (sub_ne_zero.mpr (phases.inj.ne hi.symm))

end Quench.Potts.Three.Modular
end
