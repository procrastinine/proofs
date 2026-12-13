module

public import Quench.Three.Characters.ModularProjection

/-!
# Only one projection is needed to determine the entire space

The matrix units produce a weighted column with the vacuum projection
as its first component. If that projection vanishes on the space,
all the other spectral projections vanish as well.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open FourPhase

namespace Space

variable (B : Space) {F : B.V} {z a : ℂ}

def component (i : Index) : Module.End ℂ B.V :=
  (weight i : ℂ)⁻¹ • B.relations.E model i 0

theorem component_zero : B.component 0 = phases.projector B.T 0 := by
  rw [component,show weight 0 = 1 from rfl,Complex.ofReal_one,inv_one,one_smul,
    B.relations.E_diag]

theorem T_component (i : Index) :
    B.T * B.component i = phases.z i • B.component i := by
  rw [component,mul_smul_comm,B.relations.T_E,smul_comm]

theorem S_component (i : Index) :
    B.S * B.component i = ∑ j, entry i j • B.component j := by
  rw [component,mul_smul_comm,B.relations.S_E,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [component,smul_smul,smul_smul]
  have hi : (weight i:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos i).ne'
  have hj : (weight j:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weight_pos j).ne'
  have he : (weight i:ℂ)⁻¹ * model.B j i = entry i j * (weight j:ℂ)⁻¹ := by
    rw [inv_mul_eq_div,← div_eq_mul_inv,div_eq_div_iff hi hj,mul_comm _ (weight j:ℂ),
      mul_comm _ (weight i:ℂ)]
    exact detailed j i
  rw [he]

theorem column (F : B.V) : Column (fun i => (B.component i F).val) := by
  constructor
  · intro i z _
    rw [← B.T_apply,← mul_apply_eq_comp,B.T_component]
    rfl
  · intro i z _
    rw [← B.S_apply,← mul_apply_eq_comp,B.S_component,LinearMap.sum_apply]
    simp only [Submodule.coe_sum,LinearMap.smul_apply,SetLike.val_smul_of_tower,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  · exact fun i => (B.reg (B.component i F)).diff
  exact fun i => (B.reg (B.component i F)).lead

theorem projected_value (ha : Lead F.val a) (hz : 0 < z.im) :
    (phases.projector B.T 0 F).val z = a*f 0 z := by
  rw [← B.component_zero]
  exact (B.column F).unique (by rw [B.component_zero];exact B.leading ha) 0 hz

theorem vanishing (h : ∀ F : B.V, Lead F.val 0) : ∀ F : B.V, F = 0 := by
  have hp : phases.projector B.T 0 = 0 := by
    apply LinearMap.ext
    intro F
    apply B.ext
    intro z hz
    rw [B.projected_value (h F) hz,zero_mul]
    rfl
  have he (i : Index) : B.relations.E model i i = 0 := by
    have h₁ := B.relations.E_left model 0 i
    rw [hp,zero_mul] at h₁
    have h₂ := B.relations.E_mul model i 0 0 i
    rw [ite_eq_left rfl,← h₁,mul_zero] at h₂
    exact h₂.symm
  have h₁ := B.relations.E_sum model
  simp only [he,sum_const_zero] at h₁
  intro F
  exact congrArg (fun A : Module.End ℂ B.V => A F) h₁.symm

end Space

end Quench.Potts.Three.Modular
end
