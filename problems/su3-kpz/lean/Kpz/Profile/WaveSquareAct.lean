module

public import Kpz.Profile.WaveSquareFourier

/-!
# Action of a continuous kernel on arbitrary square-integrable vectors

Taking the inner product against a row gives a continuous representative
of the output. Checking the Fourier modes identifies this representative
with the operator defined from the columns.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle.Kernels

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable (c : Kernels)

def rows : C(Point,Space) :=
  let d : Kernels := ⟨fun p => conj (c p),by fun_prop⟩
  ⟨fun x => ContinuousMap.toLp 2 law ℂ (d.curry x),
    (ContinuousMap.toLp 2 law ℂ).continuous.comp d.curry.continuous⟩

def action : Space →L[ℂ] C(Point,ℂ) := by
  let A : Space →ₗ[ℂ] C(Point,ℂ) :=
    { toFun := fun u => ⟨fun x => ⟪rows c x,u⟫_ℂ, by fun_prop⟩
      map_add' := fun u v => by ext x; exact inner_add_right (𝕜:=ℂ) (rows c x) u v
      map_smul' := fun z u => by ext x; exact inner_smul_right (rows c x) u z }
  exact A.mkContinuous ‖rows c‖ fun u =>
    (ContinuousMap.norm_le _ (by positivity)).mpr fun x =>
      (norm_inner_le_norm (rows c x) u).trans
        (mul_le_mul_of_nonneg_right ((rows c).norm_coe_le_norm x) (norm_nonneg u))

lemma action_basis (j : ℤ) : action c (basis j) = column c j := by
  ext x
  let r : C(Point,ℂ) := ⟨fun y => conj (c (x,y)),by fun_prop⟩
  change ⟪ContinuousMap.toLp 2 law ℂ r, basis j⟫_ℂ = ∫ y, c (x,y) * mode j y ∂law
  rw [mode_basis,ContinuousMap.inner_toLp]
  simp only [mode,r,ContinuousMap.coe_mk,starRingEnd_self_apply,mul_comm]

lemma action_op : ideal.op (lift c) = (ContinuousMap.toLp 2 law ℂ).comp (action c) := by
  apply ext_basis
  intro j
  rw [ContinuousLinearMap.comp_apply,action_basis,lift_apply,ideal_basis]
  rfl

lemma action_integral (v : Space) (g : Point → ℂ) (hg : v =ᵐ[law] g) (x : Point) :
    action c v x = ∫ y, c (x,y) * g y ∂law := by
  let r : C(Point,ℂ) := ⟨fun y => conj (c (x,y)),by fun_prop⟩
  change ⟪ContinuousMap.toLp 2 law ℂ r,v⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) law r] with y hy hr
  rw [hr,hy,RCLike.inner_apply]
  simp [r,mul_comm]

theorem test (u v : Space) (f g : Point → ℂ) (hf : u =ᵐ[law] f) (hg : v =ᵐ[law] g) :
    ⟪u,ideal.op (lift c) v⟫_ℂ = ∫ x, conj (f x) * (∫ y, c (x,y) * g y ∂law) ∂law := by
  rw [action_op,ContinuousLinearMap.comp_apply,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) law (action c v)] with x hx hv
  rw [hv,hx,RCLike.inner_apply,action_integral c v g hg]
  exact mul_comm _ _

end Kpz.Profile.UniformColour.Certificate.Square.Circle.Kernels

