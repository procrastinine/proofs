module

public import Kpz.Profile.WaveSquareRegularPart

/-!
# Products of multipliers and continuous kernels

The two variables of a continuous kernel correspond to multiplication
on the output and input. The commutator with the shift determines a
kernel operator from these identities and its behavior on large modes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap Filter
open scoped InnerProductSpace ComplexConjugate Topology

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur Symbol

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

namespace Kernels

def operator : Kernels →L[ℂ] Op Space := Columns.inclusion.comp lift

lemma to_operator (c : Kernels) : operator c = ideal.op (lift c) := rfl

def output (f : Symbol) (c : Kernels) : Kernels :=
  ⟨fun p => f p.1 * c p, (f.continuous.comp continuous_fst).mul c.continuous⟩

def input (c : Kernels) (f : Symbol) : Kernels :=
  ⟨fun p => c p * f p.2, c.continuous.mul (f.continuous.comp continuous_snd)⟩

lemma operator_output (f : Symbol) (c : Kernels) :
    operator (output f c) = multiplier f * operator c := by
  apply ext_basis
  intro j
  rw [to_operator,action_op,to_operator,action_op,mul_apply_eq_comp,comp_apply,comp_apply,
    apply_toLp,action_basis,action_basis]
  congr 1
  ext x
  simp only [column,output,ContinuousMap.mul_apply,ContinuousMap.coe_mk,mul_assoc,
    integral_const_mul]

lemma operator_input (c : Kernels) (f : Symbol) :
    operator (input c f) = operator c * multiplier f := by
  apply ext_basis
  intro j
  rw [to_operator,action_op,to_operator,action_op,mul_apply_eq_comp,comp_apply,comp_apply,
    action_basis,mode_basis,apply_toLp]
  congr 1
  ext x
  rw [action_integral _ _ _ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) law _)]
  simp only [column,input,ContinuousMap.mul_apply,ContinuousMap.coe_mk,mul_assoc,mode]

variable {K₀ Z : Op Space}

lemma large_mode (c : Kernels) (i j : ℤ) :
    Tendsto (fun k : ℕ => ⟪basis (i+k),operator c (basis (j+k))⟫_ℂ) atTop (𝓝 0) := by
  have hs : Tendsto (fun k : ℕ => ‖lift c (j+k)‖^2) atTop (𝓝 0) :=
    (((Columns.sum_norm (lift c)).summable).comp_injective
      (show Function.Injective (fun k : ℕ => j+(k:ℤ)) from fun _ _ h => by
        dsimp at h; omega)).tendsto_atTop_zero
  have ht : Tendsto (fun k : ℕ => ‖lift c (j+k)‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  refine squeeze_zero_norm ?_ ht
  intro k
  rw [to_operator,ideal_basis]
  simpa only [basis.orthonormal.norm_eq_one,one_mul] using
    norm_inner_le_norm (𝕜:=ℂ) (basis (i+k)) (lift c (j+k))

lemma rigidity {M : Op Space} (c : Kernels)
    (hz : ∀ j : ℤ, Z (basis j) = basis (j+1))
    (h : bracket M Z = bracket (operator c) Z)
    (hu : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j → ⟪basis i,M (basis j)⟫_ℂ = 0) :
    M = operator c := by
  let T := M - operator c
  have he : T * Z = Z * T := by
    unfold T
    rw [sub_mul,mul_sub,sub_eq_sub_iff_sub_eq_sub]
    exact h
  have hshift (i j : ℤ) (k : ℕ) :
      ⟪basis (i+k),T (basis (j+k))⟫_ℂ = ⟪basis i,T (basis j)⟫_ℂ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc,← add_assoc,← hz (j+k),← mul_apply_eq_comp,he,
        mul_apply_eq_comp,backshift hz,add_sub_cancel_right,ih]
  apply ext_matrix
  intro i j
  have h₀ : Tendsto (fun _ : ℕ => ⟪basis i,T (basis j)⟫_ℂ) atTop (𝓝 0) := by
    refine (show Tendsto (fun k : ℕ => -⟪basis (i+k),operator c (basis (j+k))⟫_ℂ)
      atTop (𝓝 0) by simpa using (large_mode c i j).neg).congr' ?_
    filter_upwards [eventually_ge_atTop (i.natAbs+j.natAbs)] with k hk
    rw [← hshift i j k]
    simp only [T,_root_.sub_apply,inner_sub_right,hu (i+k) (j+k) (by omega) (by omega),zero_sub]
  have he := tendsto_nhds_unique tendsto_const_nhds h₀
  simp only [T,_root_.sub_apply,inner_sub_right,sub_eq_zero] at he
  exact he

end Kernels

end Kpz.Profile.UniformColour.Certificate.Square.Circle
