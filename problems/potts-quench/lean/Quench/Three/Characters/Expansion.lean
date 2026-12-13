module

public import Quench.Three.Characters.PartitionIdentity

/-!
# Coefficients of a chiral power series

Uniqueness and extraction at the cusp follow from the one-dimensional
thermal transform. This allows the lattice multiplicities themselves
to determine the coefficients of the theta quotients.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

def Expansion (c : ℕ → ℂ) (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → HasSum (fun m => c m * turn m z) (F z)

namespace Expansion

variable {c d : ℕ → ℂ} {F G : ℂ → ℂ}

theorem congr (h : Expansion c F) (he : ∀ z : ℂ, 0 < z.im → F z = G z) :
    Expansion c G := fun z hz => (he z hz) ▸ h z hz

theorem sub (h : Expansion c F) (k : Expansion d G) : Expansion (c-d) (fun z => F z-G z) := by
  intro z hz
  simp only [Pi.sub_apply,sub_mul]
  exact (h z hz).sub (k z hz)

theorem mul (h : Expansion c F) (a : ℂ) : Expansion (fun m => a*c m) (fun z => a*F z) := by
  intro z hz
  simp only [mul_assoc]
  exact (h z hz).mul_left a

def freq (m : ℕ) : ℝ := 2*π*m

theorem along_axis (h : Expansion c F) {y : ℝ} (hy : 0 < y) :
    HasSum (fun m => Real.exp (-y*freq m) • c m) (F (axis y)) := by
  have he (m : ℕ) : Real.exp (-y*freq m) • c m = c m * turn m (axis y) := by
    rw [turn_axis,real_smul,mul_comm]
    unfold freq
    ring_nf
  simp_rw [he]
  exact h _ (by simpa using hy)

theorem summable (h : Expansion c F) : Summable (fun m => ‖Real.exp (-freq m) • c m‖) := by
  simpa only [neg_one_mul] using (h.along_axis one_pos).summable.norm

theorem constant (h : Expansion c F) :
    Tendsto (fun y : ℝ => F (axis y)) atTop (𝓝 (c 0)) := by
  have hp (b : ℕ) (hb : b ≠ 0) (_ : c b ≠ 0) : freq 0 < freq b := by
    simp only [freq,Nat.cast_zero,mul_zero]
    positivity
  have ht := first_term 0 hp h.summable
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [(h.along_axis hy).tsum_eq,show freq 0 = 0 by simp [freq],mul_zero,Real.exp_zero,one_smul]

theorem unique (h : Expansion c F) (k : Expansion d F) : c = d := by
  have h₁ : Function.Injective freq := fun _ _ he =>
    Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (show 2*π ≠ 0 by positivity) he)
  have h₂ (r : ℝ) : {m | freq m ≤ r}.Finite := by
    refine (Set.finite_Iic ⌈r/(2*π)⌉₊).subset fun m hm => ?_
    exact_mod_cast ((le_div_iff₀ (by positivity : 0 < 2*π)).mpr
      (le_trans (mul_comm (m:ℝ) (2*π)).le hm)).trans (Nat.le_ceil _)
  have h₃ := h.sub k
  have hz : ∀ᶠ y : ℝ in atTop, (∑' m, Real.exp (-y*freq m) • (c-d) m) = 0 := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    rw [(h₃.along_axis hy).tsum_eq,sub_self]
  exact funext fun m => sub_eq_zero.mp (thermal_injective h₁ h₂ h₃.summable hz m)

end Expansion

end Quench.Potts.Three.Modular
end
