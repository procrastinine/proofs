module

public import Quench.Potts.Homogeneous
public import Quench.Potts.Generator
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Topology.Instances.Matrix

/-!
# A common eigenline of positive physical transfers

Take one nonzero amplitude as a coordinate for eigenvalues along this
line. Continuation in a single complex variable gives the eigenvalue
equations for all polynomial and homogeneous transfers.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J}

omit [DecidableEq J] in
theorem transfer_ofReal (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) (r : ℝ) :
    transfer C s (r : ℂ) = (T (C := C) s r).map Complex.ofReal := by
  ext b a
  simp [transfer, T, row, δ, q, Complex.ofReal_prod, apply_ite Complex.ofReal]

/-- One joint eigenvector of the transfers with positive real weight. -/
structure RowLine (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) where
  v : (J → C) → ℂ
  ne : v ≠ 0
  eigen : ∀ r : ℝ, 0 < r → ∃ z : ℂ, transfer C s (r : ℂ) *ᵥ v = z • v

namespace RowLine

variable (L : RowLine C s)

theorem exists_ne : ∃ i, L.v i ≠ 0 := Function.ne_iff.mp L.ne

def pivot : J → C := L.exists_ne.choose

theorem pivot_ne : L.v L.pivot ≠ 0 := L.exists_ne.choose_spec

/-- For a matrix preserving the line this functional is its eigenvalue. -/
def value (M : Matrix (J → C) (J → C) ℂ) : ℂ := (M *ᵥ L.v) L.pivot / L.v L.pivot

variable {M N : Matrix (J → C) (J → C) ℂ} {z w : ℂ}

theorem value_eq (h : M *ᵥ L.v = z • L.v) : L.value M = z := by
  rw [value, h, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ L.pivot_ne]

theorem unique (h : M *ᵥ L.v = z • L.v) (h' : M *ᵥ L.v = w • L.v) : z = w :=
  (L.value_eq h).symm.trans (L.value_eq h')

theorem value_mul (M : Matrix (J → C) (J → C) ℂ) (h : N *ᵥ L.v = z • L.v) :
    L.value (M*N) = L.value M * z := by
  rw [value, value, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem value_smul (z : ℂ) (M : Matrix (J → C) (J → C) ℂ) :
    L.value (z • M) = z * L.value M := by
  rw [value, value, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

theorem value_add (M N : Matrix (J → C) (J → C) ℂ) :
    L.value (M+N) = L.value M + L.value N := by
  rw [value, value, value, Matrix.add_mulVec, Pi.add_apply, add_div]

theorem value_sub (M N : Matrix (J → C) (J → C) ℂ) :
    L.value (M-N) = L.value M - L.value N := by
  rw [value, value, value, Matrix.sub_mulVec, Pi.sub_apply, sub_div]

theorem value_one : L.value 1 = 1 :=
  L.value_eq (by rw [Matrix.one_mulVec, one_smul])

theorem continuous_value : Continuous L.value := by
  unfold value
  simp only [Matrix.mulVec, dotProduct]
  exact (continuous_finsetSum _ fun i _ =>
    (continuous_id.matrix_elem L.pivot i).mul continuous_const).div_const _

theorem differentiable_entry {f : ℂ → Matrix (J → C) (J → C) ℂ}
    (hf : ∀ a b, Differentiable ℂ (fun z => f z a b)) (a : J → C) :
    Differentiable ℂ fun z => (f z *ᵥ L.v) a := by
  simp only [Matrix.mulVec, dotProduct]
  exact Differentiable.fun_sum fun b _ => (hf a b).mul_const (L.v b)

theorem differentiable_value {f : ℂ → Matrix (J → C) (J → C) ℂ}
    (hf : ∀ a b, Differentiable ℂ (fun z => f z a b)) :
    Differentiable ℂ fun z => L.value (f z) :=
  (L.differentiable_entry hf _).div_const _

private theorem continuation {f : ℂ → Matrix (J → C) (J → C) ℂ}
    (hf : ∀ a b, Differentiable ℂ (fun z => f z a b))
    (h : ∀ r : ℝ, 0 < r → ∃ z : ℂ, f (r : ℂ) *ᵥ L.v = z • L.v) (z : ℂ) :
    f z *ᵥ L.v = L.value (f z) • L.v := by
  have hi : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_nhdsWithin_of_tendsto_nhds Complex.continuous_ofReal.continuousAt
    · exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx =>
        Complex.ofReal_ne_one.mpr hx)
  funext a
  let g := fun t => (f t *ᵥ L.v) a
  let k := fun t => L.value (f t) * L.v a
  have hg : AnalyticOnNhd ℂ g Set.univ :=
    fun t _ => (L.differentiable_entry hf a).analyticAt t
  have hk : AnalyticOnNhd ℂ k Set.univ :=
    fun t _ => ((L.differentiable_value hf).mul_const _).analyticAt t
  suffices he : g = k from congrFun he z
  refine hg.eq_of_frequently_eq hk (hi.frequently ?_)
  refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
  filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  obtain ⟨w, hw⟩ := h x hx
  simp only [g, k, L.value_eq hw, hw, Pi.smul_apply, smul_eq_mul]

/-- Positive real rows suffice for all complex weights. -/
theorem transfer_eigen (r : ℂ) : transfer C s r *ᵥ L.v = L.value (transfer C s r) • L.v := by
  refine L.continuation (f := fun z => transfer C s z) ?_ L.eigen r
  intro a b
  simp only [transfer, Matrix.of_apply]
  exact Differentiable.fun_finsetProd fun i _ => by fun_prop

/-- The polynomial extension includes the endpoint with first weight zero. -/
theorem homogeneous_eigen (a d : ℂ) :
    homogeneous C s a d *ᵥ L.v = L.value (homogeneous C s a d) • L.v := by
  refine L.continuation (f := fun z => homogeneous C s z d) ?_ ?_ a
  · intro j k
    simp only [homogeneous, Matrix.of_apply]
    exact Differentiable.fun_finsetProd fun i _ => by fun_prop
  intro r hr
  rw [homogeneous_transfer C s (Complex.ofReal_ne_zero.mpr hr.ne'), Matrix.smul_mulVec,
    L.transfer_eigen, smul_smul]
  exact ⟨_, rfl⟩

end RowLine

end Quench.Potts
end
