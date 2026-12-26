import Kpz.ThermalPressure.KernelExchange
import Kpz.ThermalPressure.KernelSpin
import Kpz.Profile.ScatterPairCrossing
import Kpz.Profile.ScatterSquareParity
import Kpz.ThermalPressure.KernelPaired
import Kpz.ThermalDefect.Continuation

/-!
# The exchange matrix on the complex strip

The exchange of two copies of a rectangle was constructed in two ways: from
the channels of the pair, and from a joint highest vector. Both fix the
highest vector and exchange the same rational matrices, so they agree at
real rapidities, and by analyticity on the strip where both are regular.
The positive root that makes two rows at conjugate rapidities unitary is
therefore the same in both constructions.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.ThermalDefect Kpz.ThermalDefect.Slots
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalPressure.Kernel

open Braid hiding Mat

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {X Y : Matrix (Fin d) (Fin d) (Mat ι)} {V : Mat ι} {ξ : ι → ℂ} {u v : ℂ}

omit [NeZero d] [Nonempty ι] in
lemma flat_factor (X : Matrix (Fin d) (Fin d) (Mat ι)) (u z : ℂ) :
    flatten (spectralFactor X u z) = (z+u) • (1 : PairM ι (Fin d)) + Complex.I • flatten X := by
  rw [spectralFactor,map_add,map_smul,map_smul,map_one]

/-- An exchange of all spectral factors is an exchange at the shifted rapidity. -/
lemma shift_of_factors (hξ : V *ᵥ ξ = ξ)
    (h : ∀ z, Intertwines V (spectralFactor X u z * spectralFactor Y v z)
      (spectralFactor X v z * spectralFactor Y u z)) :
    ShiftExchange X Y ξ (exchangeParam u v) V := by
  have hz (z : ℂ) := (h z).flatten_eq
  simp only [map_mul,flat_factor] at hz
  have hI (A : PairM ι (Fin d)) : Complex.I • Complex.I • A = -A := by
    rw [smul_smul,Complex.I_mul_I,neg_one_smul]
  set W := auxHom ι (Fin d) V
  set x := flatten X
  set y := flatten Y
  have h₀ := hz (-v)
  have h₁ := hz (1-v)
  simp only [neg_add_cancel,sub_add_cancel,zero_smul,zero_add,one_smul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,hI,smul_add,
    Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc] at h₀ h₁
  refine ⟨hξ,flatten_intertwines ?_,flatten_intertwines ?_⟩
  · simp only [map_add,Matrix.mul_add,Matrix.add_mul]
    apply smul_right_injective _ Complex.I_ne_zero
    dsimp only
    linear_combination (norm := module) h₁ - h₀
  · simp only [map_mul,map_add,map_smul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,exchangeParam,← Matrix.mul_assoc]
    linear_combination (norm := module) (-1:ℂ) • h₀

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n d a s : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d)

omit [Nonempty ι] in
lemma swap_top (ξ : ι → ℂ) : (swapM : Mat (ι × ι)) *ᵥ pairVector ξ ξ = pairVector ξ ξ := by
  rw [swap_action]
  funext p
  exact mul_comm _ _

/-- At a real difference the two exchanges agree. -/
lemma strip_real_eq (u : ℝ) :
    exchangeAt hS R R ha.le ha.le u = swapM * R.stripMatrix ha₀ ha (-Complex.I * u) := by
  have h := exchangeAt_exchanges hS R R ha.le ha.le ha₀ ha₀ u 0
  rw [sub_zero] at h
  have ht : |(exchangeParam u (0:ℝ)).re| < 1 := by rw [exchangeParam_real]; norm_num
  have he : swapM * exchangeAt hS R R ha.le ha.le u = R.stripMatrix ha₀ ha (exchangeParam u (0:ℝ)) := by
    refine ShiftExchange.unique (shift_of_factors ?_ fun z => ?_) (R.strip_spec ha₀ ha ht)
      (R.pairB_quadratic ha.le).square R.pair_joint (R.pairZ_add_unit ha₀ ha ht)
    · rw [← mulVec_mulVec]
      exact (congrArg _ h.1).trans (swap_top _)
    · refine Intertwines.trans ?_ (h.2 z)
      intro i j
      have hs := register_swap_factors R.centered u (0:ℝ) z i j
      have hq := congrArg (fun M => swapM * M * swapM) hs
      simp only [Matrix.mul_assoc,swapM_mul_swapM,Matrix.mul_one] at hq
      simp only [← Matrix.mul_assoc,swapM_mul_swapM,Matrix.one_mul] at hq
      exact hq.symm
  rw [exchangeParam,Complex.ofReal_zero,sub_zero] at he
  rw [← he,← Matrix.mul_assoc,swapM_mul_swapM,Matrix.one_mul]

/-- The two exchanges agree on the strip where both are regular. -/
theorem strip_eq {z : ℂ} (hz : |z.im| < 1) :
    spectralGate (spectrum R R hS ha.le ha.le) (chart R R hS ha.le ha.le) z =
      swapM * R.stripMatrix ha₀ ha (-Complex.I * z) := by
  have hc : IsPreconnected wide := by
    have : wide = Complex.im ⁻¹' Set.Ioo (-1) 1 := Set.ext fun z => abs_lt (a:=z.im) (b:=1)
    rw [this]
    exact ((convex_Ioo (-1:ℝ) 1).linear_preimage Complex.imLm).isPreconnected
  have ho : IsOpen wide := isOpen_lt Complex.continuous_im.abs continuous_const
  have hp := phases R R hS ha.le ha.le
  refine along_connected (f:=spectralGate (spectrum R R hS ha.le ha.le) (chart R R hS ha.le ha.le))
    (g:=fun z => swapM * R.stripMatrix ha₀ ha (-Complex.I * z)) hc (by simp [wide])
    ((exchange_differentiable _ hp).1.analyticOnNhd ho) (DifferentiableOn.analyticOnNhd ?_ ho)
    (fun u => ?_) hz
  · intro w hw
    have hr : |(-Complex.I * w).re| < 1 := by
      simpa [Complex.mul_re] using show |w.im| < 1 from hw
    refine DifferentiableAt.differentiableWithinAt ?_
    exact (differentiableAt_const _).mul ((R.differentiable_strip ha₀ ha hr).comp w
      ((differentiableAt_const _).mul differentiableAt_id))
  · rw [← strip_real_eq hS R ha₀ ha u,exchangeAt,spectralGate,raw_real]

open scoped MatrixOrder ComplexOrder in
omit [Nonempty ι] in
lemma op_positive {N : ℕ} {G : LieAlg N} {J : Type} [Fintype J] {A B : LaxFamily.Rep G ι}
    (E : PairSpectrum A B J) {f : J → ℝ} (hf : ∀ j, 0 ≤ f j) :
    0 ≤ E.op (fun j => (f j : ℂ)) := by
  rw [Matrix.nonneg_iff_posSemidef]
  have h : E.op (fun j => (f j : ℂ)) =
      (E.op fun j => (Real.sqrt (f j) : ℂ))ᴴ * E.op (fun j => (Real.sqrt (f j) : ℂ)) := by
    rw [E.op_star,E.op_mul]
    congr 1
    funext j
    rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Real.mul_self_sqrt (hf j)]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _

open scoped MatrixOrder ComplexOrder in
/-- The two positive roots agree. -/
theorem root_eq {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1/2) :
    rootOp (spectrum R R hS ha.le ha.le) (chart R R hS ha.le ha.le) y =
      R.pairRoot ha₀ ha (2*y) := by
  let E := spectrum R R hS ha.le ha.le
  let C := chart R R hS ha.le ha.le
  have hw := wide_chart (heights R R hS ha.le ha.le)
  have h₀ : (0 : Mat (ι × ι)) ≤ rootOp E C y := op_positive E fun _ => Real.sqrt_nonneg _
  have h₁ := root_square (S:=E) hw hy hy' (at_zero R hS ha.le)
  have h₂ : |(2*(y*Complex.I)).im| < 1 := by
    have : (2*((y:ℂ)*Complex.I)).im = 2*y := by simp
    rw [this,abs_of_nonneg (by linarith)]; linarith
  rw [(root_star (S:=E) (C':=C)).1,strip_eq hS R ha₀ ha h₂,← Matrix.mul_assoc,swapM_mul_swapM,
    Matrix.one_mul,show -Complex.I * (2*((y:ℂ)*Complex.I)) = ((2*y:ℝ):ℂ) by
      push_cast; linear_combination (-2*(y:ℂ)) * Complex.I_mul_I] at h₁
  rw [pairRoot,← h₁]
  exact (CFC.sqrt_mul_self _ h₀).symm

end Kpz.ThermalPressure.Kernel
