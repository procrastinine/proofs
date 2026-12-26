import Kpz.ThermalCorrected.ImaginaryShift

/-!
# A single term of the averaged current

A term can represent an entire product of rows, possibly followed
by a reordering. Its two charges are taken in the respective
incoming and outgoing coordinates. The imaginary-time primitive
is taken on the outgoing physical current before transport.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Corrected.Window Weighted

namespace FiniteRow

variable [Nonempty ι] {μ : Measure ℝ} {T D t : ℝ}

open Auxiliary

structure Route (H J : M ι) where
  K : M ι
  U : unitary (M ι)
  A : M ι
  B : M ι
  herm : Kᴴ = K
  incoming : spinDeriv H A = -J
  outgoing : spinDeriv K B = -J

variable {J : M ι} {a r N m : ℕ} {C ε : ℝ}

namespace Route

variable (R : Route H J)

def gap := ‖(R.U:M ι)*H-R.K*R.U‖

def spin := carried R.U R.A R.B

def offset (β : ℝ) := correction R.K β J

def image (β : ℝ) := conjugate R.U⁻¹ (imagAverage R.K β J)

def adjusted (β : ℝ) := carried R.U R.A (R.B-R.offset β)

omit [Nonempty ι] in
theorem adjusted_eq (β : ℝ) :
    R.adjusted β = R.spin + conjugate R.U⁻¹ (R.offset β) := by
  simp only [adjusted,spin,carried,conjugate,mul_sub,sub_mul]
  abel

omit [Nonempty ι] in
theorem adjust_error (β : ℝ) :
    ‖spinDeriv H (R.adjusted β) - (R.image β - J)‖ ≤
      2*R.gap*(‖R.B‖+‖R.offset β‖) :=
  corrected_error R.U R.A R.B J β R.incoming R.outgoing

/-- The cost of an individual product. The extra strip width
permits estimating the norm of its primitive by interpolation. -/
structure Sizes (R : Route H J) (β C ε : ℝ) (m r N : ℕ) : Prop where
  spin : thermalNorm H β R.spin ≤ C*(r:ℝ)^(2/3+ε)*Real.sqrt N
  charge : ‖R.B‖ ≤ C*(N:ℝ)^2
  train : R.gap*(N:ℝ)^4 ≤ 1
  current : thermalNorm R.K β J ≤ C*Real.sqrt N
  strip : ∀ t : ℝ, |t| ≤ 2^m * |β| → ‖imaginary R.K t J‖ ≤ C*N

variable {R}

omit [Nonempty ι] in
theorem Sizes.offset_norm (h : R.Sizes β C ε m r N) :
    ‖R.offset β‖ ≤ |β| * (C*N) := by
  apply correction_norm
  intro t ht
  exact h.strip _ (ht.trans (le_mul_of_one_le_left (abs_nonneg _)
    (one_le_pow₀ (by norm_num))))

omit [Nonempty ι] in
theorem error_bound (hcharge : ‖R.B‖ ≤ C*(N:ℝ)^2)
    (hoff : ‖R.offset β‖ ≤ |β| * (C*N)) (htrain : R.gap*(N:ℝ)^4 ≤ 1) (hc : 1 ≤ C) (hr : r ≤ N)
    (hn : 1 ≤ N) :
    ‖spinDeriv H (R.adjusted β) - (R.image β-J)‖ * r ≤
      (3*C*(|β|+1))*Real.sqrt N := by
  have ht : 0 ≤ R.gap := norm_nonneg _
  have hc' : 0 < C := by linarith
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : (r:ℝ) ≤ N := by exact_mod_cast hr
  have h₂ : (N:ℝ) ≤ (N:ℝ)^2 := le_self_pow₀ hn' (by decide)
  calc
    _ ≤ 2*R.gap*(C*(N:ℝ)^2+|β| * (C*N))*N := by
      gcongr
      exact (R.adjust_error _).trans (mul_le_mul_of_nonneg_left
        (add_le_add hcharge hoff) (by positivity))
    _ ≤ 2*R.gap*(C*(N:ℝ)^2+|β| * (C*(N:ℝ)^2))*N := by gcongr
    _ = 2*C*(|β|+1)*(R.gap*(N:ℝ)^3) := by ring
    _ ≤ 3*C*(|β|+1)*Real.sqrt N := by
      have he := (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn' (by decide : 3 ≤ 4)) ht).trans htrain
      have he' := he.trans (Real.one_le_sqrt.mpr hn')
      gcongr
      norm_num

omit [Nonempty ι] in
theorem Sizes.error (h : R.Sizes β C ε m r N) (hc : 1 ≤ C) (hr : r ≤ N)
    (hn : 1 ≤ N) :
    ‖spinDeriv H (R.adjusted β) - (R.image β-J)‖ * r ≤
      (3*C*(|β|+1))*Real.sqrt N := error_bound h.charge h.offset_norm h.train hc hr hn

omit [Nonempty ι] in
theorem product_error (hcharge : ‖R.B‖ ≤ C*(N:ℝ)^2)
    (htrain : R.gap*(N:ℝ)^4 ≤ 1) (hc : 1 ≤ C) (hr : r ≤ N) (hn : 1 ≤ N) :
    ‖spinDeriv H R.spin - (R.image 0-J)‖ * r ≤ 3*C*Real.sqrt N := by
  have h := error_bound (β:=0) hcharge (by simp [offset,correction]) htrain hc hr hn
  simpa only [spin,adjusted,offset,correction,Complex.ofReal_zero,mul_zero,zero_smul,sub_zero,
    abs_zero,zero_add,mul_one] using h

omit [Nonempty ι] in
theorem Sizes.comparison (h : R.Sizes β C ε m r N) (hc : 1 ≤ C)
    (hn : 1 ≤ N) (hN : 2*|β|^3*C^2 ≤ (N:ℝ)) :
    2*|β| *R.gap*‖R.offset β‖^2 ≤ 1 := by
  have ht : 0 ≤ R.gap := norm_nonneg _
  have hc' : 0 < C := by linarith
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  calc
    _ ≤ 2*|β| *R.gap*(|β| * (C*N))^2 := by gcongr; exact h.offset_norm
    _ = R.gap*(2*|β|^3*C^2)*(N:ℝ)^2 := by ring
    _ ≤ R.gap*(N:ℝ)*(N:ℝ)^2 := by gcongr
    _ = R.gap*(N:ℝ)^3 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn' (by decide)) ht).trans h.train

theorem Sizes.adjusted_norm (h : R.Sizes β C ε m r (r^a)) (hh : Hᴴ = H)
    (hc : 1 ≤ C) (hr : 1 ≤ r) (ha : a ≤ 2^m) (he : 0 ≤ ε)
    (hN : 2*|β|^3*C^2 ≤ (↑(r^a):ℝ)) :
    thermalNorm H β (R.adjusted β) ≤
      (3*C*(|β|+1))*(r:ℝ)^(2/3+ε)*Real.sqrt (↑(r^a)) := by
  have hn : 1 ≤ r^a := one_le_pow₀ hr
  have hv : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hw : (1:ℝ) ≤ ↑(r^a) := by exact_mod_cast hn
  have hc' : 0 < C := by linarith
  have ht := thermal_shift hh R.herm R.U _ (h.comparison hc hn hN)
  have hd := correction_bound R.herm hr ha hc'.le h.current h.strip
  have hq : Real.sqrt r ≤ (r:ℝ)^(2/3+ε) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hv (by linarith)
  let D := C*(r:ℝ)^(2/3+ε)*Real.sqrt (↑(r^a))
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc ((Real.one_le_sqrt.mpr hv).trans hq))
    (Real.one_le_sqrt.mpr hw)
  have hβ : thermalNorm R.K β (R.offset β) ≤ |β| * D := by
    refine hd.trans ?_
    unfold D
    rw [mul_right_comm C (Real.sqrt _)]
    gcongr
  rw [adjusted_eq]
  refine (thermalNorm_add _ _ _ _ hh).trans
    ((add_le_add h.spin (ht.trans (add_le_add hβ le_rfl))).trans ?_)
  calc
    D + (|β| * D + 1) ≤ 3*(|β|+1)*D := by nlinarith [abs_nonneg β]
    _ = _ := by unfold D;ring

end Route
end FiniteRow
end Kpz.ThermalTransport
