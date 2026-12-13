module

public import Quench.Three.Characters.Column

/-!
# The modular action on a space of holomorphic functions

Functions are extended by zero off the upper half-plane. This permits
pointwise algebra on ordinary functions while all analyticity and
translation conditions stay inside the upper half-plane.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase

variable {F G : ℂ → ℂ} {g k : Index → ℂ → ℂ}

structure Split (F : ℂ → ℂ) (g : Index → ℂ → ℂ) : Prop where
  value : ∀ z : ℂ, 0 < z.im → F z = ∑ i, g i z
  shift : ∀ i z, 0 < z.im → g i (z+1) = phases.z i * g i z

theorem Split.add (h : Split F g) (l : Split G k) : Split (F+G) (g+k) := by
  constructor
  · intro z hz
    simp only [Pi.add_apply,h.value z hz,l.value z hz,sum_add_distrib]
  intro i z hz
  simp only [Pi.add_apply,h.shift i z hz,l.shift i z hz,mul_add]

theorem Split.smul (h : Split F g) (a : ℂ) : Split (a • F) (a • g) := by
  constructor
  · intro z hz
    simp only [Pi.smul_apply,smul_eq_mul,h.value z hz,mul_sum]
  intro i z hz
  simp only [Pi.smul_apply,smul_eq_mul,h.shift i z hz]
  ring

structure Regular (F : ℂ → ℂ) : Prop where
  outside : ∀ z : ℂ, ¬0 < z.im → F z = 0
  diff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z
  lead : ∃ a, Lead F a
  split : ∃ g, Split F g

theorem Regular.zero : Regular 0 := by
  refine ⟨fun _ _ => rfl,fun _ _ => differentiableAt_const _,⟨0,Lead.of_decay tendsto_const_nhds⟩,
    0,?_,?_⟩ <;> simp

theorem Regular.add (h : Regular F) (k : Regular G) : Regular (F+G) := by
  obtain ⟨a,ha⟩ := h.lead
  obtain ⟨b,hb⟩ := k.lead
  obtain ⟨g,hg⟩ := h.split
  obtain ⟨u,hu⟩ := k.split
  exact ⟨fun z hz => by simp [h.outside z hz,k.outside z hz],
    fun z hz => (h.diff z hz).add (k.diff z hz),⟨_,ha.add hb⟩,_,hg.add hu⟩

theorem Regular.smul (h : Regular F) (c : ℂ) : Regular (c • F) := by
  obtain ⟨a,ha⟩ := h.lead
  obtain ⟨g,hg⟩ := h.split
  exact ⟨fun z hz => by simp [h.outside z hz],
    fun z hz => (h.diff z hz).const_mul c,⟨_,ha.mul c⟩,_,hg.smul c⟩

structure Space where
  V : Submodule ℂ (ℂ → ℂ)
  good : ∀ F ∈ V, Regular F
  translate : ∀ F ∈ V, (fun z => F (z+1)) ∈ V
  invert : ∀ F ∈ V, (fun z => F (-(1/z))) ∈ V

namespace Space

variable (B : Space)

def S : Module.End ℂ B.V where
  toFun F := ⟨fun z => F.val (-(1/z)),B.invert _ F.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def T : Module.End ℂ B.V where
  toFun F := ⟨fun z => F.val (z+1),B.translate _ F.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem S_apply (F : B.V) (z : ℂ) : (B.S F).val z = F.val (-(1/z)) := rfl

theorem T_apply (F : B.V) (z : ℂ) : (B.T F).val z = F.val (z+1) := rfl

theorem reg (F : B.V) : Regular F.val := B.good _ F.property

theorem ext {F G : B.V} (h : ∀ z : ℂ, 0 < z.im → F.val z = G.val z) : F = G := by
  apply Subtype.ext
  funext z
  by_cases hz : 0 < z.im
  · exact h z hz
  exact ((B.reg F).outside _ hz).trans ((B.reg G).outside _ hz).symm

theorem square : B.S^2 = 1 := by
  apply LinearMap.ext
  intro F
  apply B.ext
  intro z _
  change F.val (-(1 / -(1/z))) = F.val z
  simp

theorem cube : (B.S*B.T)^3 = 1 := by
  apply LinearMap.ext
  intro F
  apply B.ext
  intro z hz
  change F.val (-(1/(-(1/(-(1/z)+1))+1))+1) = F.val z
  have h₀ : z ≠ 0 := fun h => by simp [h] at hz
  have h₁ : z-1 ≠ 0 := sub_ne_zero.mpr (fun h => by simp [h] at hz)
  have h₂ : -(1/z)+1 = (z-1)/z := by field_simp;ring
  rw [h₂,show -(1/((z-1)/z))+1 = -(1/(z-1)) by field_simp;ring]
  simp

end Space

end Quench.Potts.Three.Modular
end
