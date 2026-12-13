module

public import Kpz.Profile.WaveSquareHardy

/-!
# Reality and inversion of an angular kernel

Conjugate symmetry gives a self-adjoint operator. Simultaneous inversion
of the spectral arguments changes the sign when the two Fourier
half-lines are exchanged. The diagonal has zero product measure.
-/

@[expose] public section

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {c : Kernels} {g : ℂ × ℂ → ℂ}
  (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
    2 * mode 1 y * (g (mode 1 x,mode 1 y) - 1))

lemma opposite (x : Point) : mode 1 (-x) = (mode 1 x)⁻¹ := by
  rw [mode_neg_point]
  exact fourier_neg.trans (inv_mode 1 x)

lemma mirror_mode (i : ℤ) (x : Point) : mode (-i-1) (-x) = mode i x * mode 1 x := by
  rw [mode_neg_point,show -(-i-1) = i+1 by omega]
  exact fourier_add

include hc

lemma hermitian_off (hs : ∀ x y, conj (g (mode 1 y,mode 1 x)) = g (mode 1 x,mode 1 y))
    (x y : Point) (hy : y ≠ x) : conj (c (y,x)) = c (x,y) := by
  have he := congrArg conj (hc y x)
  rw [map_mul,map_sub,inv_mode,inv_mode,map_mul,map_mul,map_ofNat,inv_mode,map_sub,map_one,hs] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr (mode_injective.ne hy))
  rw [hc]
  have hx := active 1 x
  have hy := active 1 y
  field_simp at he
  linear_combination he

lemma mirror_off (hr : ∀ x y, g ((mode 1 x)⁻¹,(mode 1 y)⁻¹) = g (mode 1 x,mode 1 y))
    (x y : Point) (hy : y ≠ x) : conj (mode 1 x) * (c (-x,-y) * mode 1 y) = -c (x,y) := by
  have he := hc (-x) (-y)
  rw [opposite,opposite,hr] at he
  rw [inv_mode]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (mode_injective.ne hy))
  rw [mul_neg,hc]
  have hx := active 1 x
  have hy := active 1 y
  field_simp at he ⊢
  linear_combination -he

lemma self_kernel (hs : ∀ x y, conj (g (mode 1 y,mode 1 x)) = g (mode 1 x,mode 1 y)) :
    star (ideal.op (Kernels.lift c)) = ideal.op (Kernels.lift c) := by
  apply ext_matrix
  intro i j
  rw [star_eq_adjoint,adjoint_inner_right,← inner_conj_symm,Kernels.lift_matrix,
    Kernels.lift_matrix,entry,entry,← integral_conj]
  have hi : Integrable (Function.uncurry
      (fun x y => conj (mode i x) * c (x,y) * mode j y)) (law.prod law) := by
    have hp : Continuous (fun p : Point × Point =>
        conj (mode i p.1) * c p * mode j p.2) :=
      ((Complex.continuous_conj.comp ((fourier i).continuous.comp continuous_fst)).mul
        c.continuous).mul ((fourier j).continuous.comp continuous_snd)
    exact hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [law.ae_ne x] with y hy
  simp only [map_mul,starRingEnd_self_apply,hermitian_off hc hs y x (Ne.symm hy)]
  ring

lemma mirror_entry (hr : ∀ x y, g ((mode 1 x)⁻¹,(mode 1 y)⁻¹) = g (mode 1 x,mode 1 y))
    (i j : ℤ) : entry c (-i-1) (-j-1) = -entry c i j := by
  rw [entry,entry,← integral_neg_eq_self,← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_neg_eq_self,← integral_neg]
  apply integral_congr_ae
  filter_upwards [law.ae_ne x] with y hy
  rw [mirror_mode,mirror_mode,map_mul]
  linear_combination conj (mode i x) * mode j y * mirror_off hc hr x y hy

omit hc in
lemma reverse_left {J : Op Space} (hj : ∀ i : ℤ, J (basis i) = basis (-i-1))
    (i : ℤ) (v : Space) : ⟪basis i,J v⟫_ℂ = ⟪basis (-i-1),v⟫_ℂ := by
  have he : star J (basis i) = basis (-i-1) := by
    apply basis.repr.injective
    apply lp.ext
    funext j
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      star_eq_adjoint,adjoint_inner_right,hj,
      orthonormal_iff_ite.mp basis.orthonormal,orthonormal_iff_ite.mp basis.orthonormal]
    split_ifs <;> first | rfl | omega
  rw [← adjoint_inner_left,← star_eq_adjoint,he]

lemma mirror_kernel (hr : ∀ x y, g ((mode 1 x)⁻¹,(mode 1 y)⁻¹) = g (mode 1 x,mode 1 y))
    {J : Op Space} (hj : ∀ i : ℤ, J (basis i) = basis (-i-1)) :
    ideal.op (Kernels.lift c) * J = -(J * ideal.op (Kernels.lift c)) := by
  apply ext_matrix
  intro i j
  rw [mul_apply_eq_comp,_root_.neg_apply,mul_apply_eq_comp,hj,inner_neg_right,reverse_left hj,
    Kernels.lift_matrix,Kernels.lift_matrix]
  simpa only [show -(-i-1)-1 = i by omega] using mirror_entry hc hr (-i-1) j

omit hc in
lemma reverse_sign {J K₀ : Op Space} (hj : ∀ i : ℤ, J (basis i) = basis (-i-1))
    (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i)) :
    K₀ * J = -(J * K₀) := by
  apply ext_basis
  intro i
  rw [mul_apply_eq_comp,_root_.neg_apply,mul_apply_eq_comp,hj,hk,hk]
  split_ifs <;> first | omega | simp only [map_neg,neg_neg,hj]

end Kpz.Profile.UniformColour.Certificate.Square.Circle
