module

public import Squeezing.GraphDynamicsEscape
public import Squeezing.VelocityStationary

@[expose] public section

/-!
# Action of the true time evolution on a compressed trajectory
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open scoped InnerProductSpace

variable {N l k : ℕ}


open Mixed Velocity NormedSpace
open Complex (I)
variable {A B Z : Op N} {x : Space N} {c t : ℝ}

def conjugate (A B Z : Op N) (t : ℝ) :=
  star (propagator A t) * Z * propagator B t

theorem conjugate_real (ha : A.toLinearMap.IsSymmetric) (B Z : Op N) (t : ℝ) :
    conjugate A B Z t = exp (t • (I • A)) * Z * exp (t • (-I • B)) := by
  have hs : star A = A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ha
  have hp (T : Op N) (z : ℂ) : t • (z • T) = (z*(t:ℂ)) • T := by
    rw [←smul_assoc,Complex.real_smul,mul_comm]
  rw [conjugate,propagator,propagator,star_exp,star_smul,hs,Complex.star_def,map_mul,
    map_neg,Complex.conj_I,neg_neg,Complex.conj_ofReal,hp,hp]

theorem conjugate_derivative (ha : A.toLinearMap.IsSymmetric) (B Z : Op N) (t : ℝ) :
    HasDerivAt (conjugate A B Z) (conjugate A B (I • (A*Z - Z*B)) t) t := by
  have hp := ((hasDerivAt_exp_smul_const (I • A) t).mul_const Z).mul
    (hasDerivAt_exp_smul_const' (-I • B) t)
  rw [show conjugate A B Z = _ from funext (conjugate_real ha B Z),conjugate_real ha]
  convert! hp using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [add_apply,mul_apply_eq_comp,smul_apply,sub_apply,map_smul,neg_smul,
    smul_sub,map_sub,map_neg]
  rw [sub_eq_add_neg]

theorem star_time_norm (ha : A.toLinearMap.IsSymmetric) (t : ℝ) (v : Space N) :
    ‖star (propagator A t) v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.star_mem (propagator_unitary ha t)) v

theorem conjugate_cancel (ha : A.toLinearMap.IsSymmetric) (B Z : Op N) (t : ℝ)
    (x : Space N) : ‖conjugate A B Z t x - Z x‖ =
      ‖Z (propagator B t x) - propagator A t (Z x)‖ := by
  have he : star (propagator A t) (propagator A t (Z x)) = Z x :=
    DFunLike.congr_fun (Unitary.mem_iff.mp (propagator_unitary ha t)).1 (Z x)
  conv_rhs => rw [←star_time_norm ha t,map_sub,he]
  rfl

theorem duhamel (ha : A.toLinearMap.IsSymmetric) (B Z : Op N) (t : ℝ)
    (h : ∀ s : ℝ, ‖(A*Z-Z*B) (propagator B s x)‖ ≤ c) :
    ‖Z (propagator B t x) - propagator A t (Z x)‖ ≤ |t| * c := by
  let f := fun s => conjugate A B Z s x
  let g := fun s => conjugate A B (I • (A*Z-Z*B)) s x
  have hf (s : ℝ) : HasDerivAt f (g s) s := by
    let ev := (ContinuousLinearMap.apply ℂ (Space N) x).restrictScalars ℝ
    exact ev.hasFDerivAt.comp_hasDerivAt s (conjugate_derivative ha B Z s)
  have hg (s : ℝ) (_hs : s ∈ Set.uIcc 0 t) : ‖g s‖ ≤ c := by
    dsimp only [g]
    rw [conjugate,mul_apply_eq_comp,mul_apply_eq_comp,star_time_norm ha,
      smul_apply,norm_smul,Complex.norm_I,one_mul]
    exact h s
  have hz : f 0 = Z x := by
    have h0 (T : Op N) : propagator T 0 = 1 := by
      have hzero : (0:ℂ) • T = (0:Op N) := by
        apply ContinuousLinearMap.ext
        intro v
        rw [smul_apply,zero_smul,zero_apply]
      rw [propagator,Complex.ofReal_zero,mul_zero,hzero,exp_zero]
    simp only [f,conjugate,h0,star_one,one_mul,mul_one]
  have ht := (convex_uIcc (𝕜:=ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hf s).hasDerivWithinAt) hg Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hz,sub_zero,Real.norm_eq_abs,mul_comm c] at ht
  rw [←conjugate_cancel ha]
  exact ht

theorem compare_flow (ha : A.toLinearMap.IsSymmetric)
    (h : ∀ s : ℝ, ‖(A-B) (propagator B s x)‖ ≤ c) (t : ℝ) :
    ‖propagator B t x - propagator A t x‖ ≤ |t| * c := by
  simpa only [one_apply_eq_self] using
    duhamel (x:=x) (c:=c) ha B 1 t (fun s => by simpa only [one_mul,mul_one] using h s)

/-- The commutator is evaluated only on the reference trajectory. -/
theorem compare_spin (ha : A.toLinearMap.IsSymmetric) {d : ℝ}
    (h : ∀ s : ℝ, ‖(A-B) (propagator B s x)‖ ≤ c)
    (hz : ∀ s : ℝ, ‖(A*Z-Z*A) (propagator B s x)‖ ≤ d) (t : ℝ) :
    ‖(translate A Z t - Z) x‖ ≤ |t| * (d + 2*‖Z‖*c) := by
  have hm := duhamel (x:=x) (c:=d+‖Z‖*c) ha B Z t (fun s => by
    have he : A*Z-Z*B = A*Z-Z*A + Z*(A-B) := by rw [mul_sub]; abel
    rw [he,add_apply,mul_apply_eq_comp Z]
    exact (norm_add_le _ _).trans (add_le_add (hz s)
      ((Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h s) (norm_nonneg _)))))
  rw [sub_apply,show translate A Z t = conjugate A A Z t from rfl,conjugate_cancel ha]
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (Z (propagator B t x)) _
    _ ≤ ‖Z‖*(|t| * c)+ |t| * (d+‖Z‖*c) := by
      rw [norm_sub_rev (Z (propagator A t x)),←map_sub]
      exact add_le_add ((Z.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (compare_flow ha h t) (norm_nonneg _))) hm
    _ = _ := by ring

end Squeezing.GraphDynamics
