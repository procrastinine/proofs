module

public import Kpz.Profile.WaveSquareRadians
public import Kpz.Profile.WaveSquareCommutator

/-!
# The shift commutator of a Cauchy kernel

Commuting a continuous kernel with the shift multiplies it by the
difference of the two spectral variables. The initial involution has
one exceptional mode. Its commutator supplies exactly the constant
that was subtracted in the regular kernel.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Schur

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {Z K₀ : Op Space}

lemma mode_sub (i : ℤ) (x : Point) :
    conj (mode (i-1) x) = conj (mode i x) * mode 1 x := by
  rw [mode,mode,mode,sub_eq_add_neg,fourier_add,fourier_neg,map_mul,starRingEnd_self_apply]

lemma backshift (hz : ∀ j : ℤ, Z (basis j) = basis (j+1)) (i : ℤ) (u : Space) :
    ⟪basis i,Z u⟫_ℂ = ⟪basis (i-1),u⟫_ℂ := by
  suffices h : star Z (basis i) = basis (i-1) by
    rw [ContinuousLinearMap.star_eq_adjoint] at h
    rw [← ContinuousLinearMap.adjoint_inner_left,h]
  apply basis.repr.injective
  apply lp.ext
  funext j
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,hz,
    orthonormal_iff_ite.mp basis.orthonormal,orthonormal_iff_ite.mp basis.orthonormal]
  split_ifs <;> first | rfl | omega

namespace Kernels

def out (c : Kernels) : Kernels :=
  ⟨fun p => mode 1 p.1 * c p, ((fourier 1).continuous.comp continuous_fst).mul c.continuous⟩

def inp (c : Kernels) : Kernels :=
  ⟨fun p => mode 1 p.2 * c p, ((fourier 1).continuous.comp continuous_snd).mul c.continuous⟩

def initial : Kernels :=
  ⟨fun p => 2 * mode 1 p.2, continuous_const.mul ((fourier 1).continuous.comp continuous_snd)⟩

def commuted (c : Kernels) : Kernels := initial + (inp c - out c)

lemma op_out (hz : ∀ j : ℤ, Z (basis j) = basis (j+1)) (c : Kernels) :
    ideal.op (lift (out c)) = Z * ideal.op (lift c) := by
  apply ext_matrix
  intro i j
  rw [lift_matrix,mul_apply_eq_comp,backshift hz,lift_matrix]
  unfold entry
  simp only [out,ContinuousMap.coe_mk,mode_sub,mul_assoc]

lemma op_inp (hz : ∀ j : ℤ, Z (basis j) = basis (j+1)) (c : Kernels) :
    ideal.op (lift (inp c)) = ideal.op (lift c) * Z := by
  apply ext_matrix
  intro i j
  rw [lift_matrix,mul_apply_eq_comp,hz,lift_matrix]
  unfold entry
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  simp only [inp,ContinuousMap.coe_mk,mode,fourier_add]
  ring

lemma initial_column (j : ℤ) (x : Point) :
    column initial j x = if j = -1 then 2 else 0 := by
  have h := orthonormal_iff_ite.mp basis.orthonormal (-1) j
  rw [mode_basis,mode_basis,ContinuousMap.inner_toLp] at h
  simp only [fourier_neg,starRingEnd_self_apply] at h
  simp only [column,initial,mode,ContinuousMap.coe_mk,mul_assoc,integral_const_mul]
  simp_rw [mul_comm (fourier 1 _)]
  rw [h]
  split_ifs <;> first | omega | norm_num

lemma op_initial (hz : ∀ j : ℤ, Z (basis j) = basis (j+1))
    (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i)) :
    ideal.op (lift initial) = bracket K₀ Z := by
  apply ext_basis
  intro j
  rw [lift_apply,ideal_basis]
  change ContinuousMap.toLp 2 law ℂ (column initial j) = _
  simp only [bracket,_root_.sub_apply,mul_apply_eq_comp,hz,hk]
  by_cases hj : j = -1
  · subst j
    have hc : column initial (-1) = fourier (0:ℤ) + fourier (0:ℤ) := by
      ext x
      rw [initial_column,ContinuousMap.add_apply]
      simp
      norm_num
    rw [hc,map_add,← mode_basis]
    rw [ite_eq_left (by omega : (0:ℤ) ≤ -1+1),ite_eq_right (by omega : ¬ (0:ℤ) ≤ -1),
      map_neg,hz,neg_add_cancel,sub_neg_eq_add]
  · have hc : column initial j = 0 := by
      ext x
      simp [initial_column,hj]
    rw [hc,map_zero]
    by_cases hn : 0 ≤ j
    · rw [ite_eq_left hn,ite_eq_left (by omega : 0 ≤ j+1),hz,sub_self]
    · rw [ite_eq_right hn,ite_eq_right (by omega : ¬ 0 ≤ j+1),map_neg,hz,sub_self]

lemma op_commuted (hz : ∀ j : ℤ, Z (basis j) = basis (j+1))
    (hk : ∀ i : ℤ, K₀ (basis i) = if 0 ≤ i then basis i else -(basis i)) (c : Kernels) :
    ideal.op (lift (commuted c)) = bracket (K₀ + ideal.op (lift c)) Z := by
  rw [commuted,map_add,map_sub,map_add,map_sub,op_initial hz hk,op_inp hz,op_out hz]
  simp only [bracket,add_mul,mul_add]
  abel

lemma commuted_value {f : ℂ × ℂ → ℂ} {c : Kernels}
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
      2 * mode 1 y * (f (mode 1 x,mode 1 y) - 1)) (x y : Point) :
    commuted c (x,y) = 2 * mode 1 y * f (mode 1 x,mode 1 y) := by
  simp only [commuted,initial,inp,out,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,ContinuousMap.coe_mk]
  rw [← sub_mul,hc]
  ring

lemma shift_norm {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {m : ℕ}
    {W : ℂ → Ω → Operator m} {c : Kernels}
    (hc : ∀ x y, (mode 1 y - mode 1 x) * c (x,y) =
      2 * mode 1 y * (kernelMean ν W (mode 1 x,mode 1 y) - 1)) :
    ShiftKernel (lift (commuted c)) ν W := by
  rw [ShiftKernel,← angular_norm]
  simp only [radians,commuted_value hc,mode_phase]

end Kernels

end Kpz.Profile.UniformColour.Certificate.Square.Circle


