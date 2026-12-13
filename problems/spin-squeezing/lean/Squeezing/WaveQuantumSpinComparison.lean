module

public import Squeezing.WaveQuantumSpinBounds

@[expose] public section

/-!
# Spatial comparison of exact spin evolutions
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open NormedSpace
open Complex (I)
variable {ι : Type*} [Fintype ι] {T : Type*} [NormedRing T] [NormedAlgebra ℂ T]
local instance : NormedAlgebra ℝ T := NormedAlgebra.restrictScalars ℝ ℂ T
open WaveLocalization
variable {G U : Bonds ι} {A B : Spins ι T}
variable {F : ι → ι → ℝ} {W : ι → ℝ} {K M P : ℝ}

variable [CompleteSpace T] {t : ℝ} {Z Y : ℝ → Spins ι T}

structure Motion (G : Bonds ι) (Z : ℝ → Spins ι T) : Prop where
  unit : ∀ t, UnitBall (Z t)
  deriv : ∀ i a t, HasDerivAt (fun u => Z u i a) (velocity G (Z t) i a) t

omit [CompleteSpace T] in
theorem Motion.continuous (h : Motion G Z) (i : ι) (a : Axis) :
    Continuous (fun t => Z t i a) :=
  continuous_iff_continuousAt.mpr (fun t => (h.deriv i a t).continuousAt)

omit [CompleteSpace T] in
theorem Motion.continuous_velocity (h : Motion G Z) (i : ι) (a : Axis) :
    Continuous (fun t => velocity G (Z t) i a) := by
  have hf (a b : Axis) : Continuous (fun t => force G (Z t) a b i) := by
    apply continuous_finsetSum
    intro j _
    exact continuous_const.smul (continuous_const.smul
      (((h.continuous i a).mul (h.continuous j b)).add
        ((h.continuous j b).mul (h.continuous i a))))
  exact (hf _ _).sub (hf _ _)

def speed (K P : ℝ) := 1+4*K*P

theorem speed_pos (hk : 0 ≤ K) (hp : 0 ≤ P) : 0 < speed K P := by
  unfold speed
  positivity

theorem Motion.compare (h : Profile F W P) (hk : 0 ≤ K)
    (hg : Majorized G F K)
    (hc : ∀ a i j, |G a i j-U a i j| ≤ K*F i j*(W i+W j))
    (hz : Motion G Z) (hy : Motion U Y) (h0 : Z 0 = Y 0)
    (ht : 0 ≤ t) (i : ι) (a : Axis) :
    ‖Z t i a - Y t i a‖ ≤ Real.exp (speed K P*t)*W i := by
  let f := fun u (ia : ι × Axis) => Z u ia.1 ia.2 - Y u ia.1 ia.2
  let g := fun u (ia : ι × Axis) => velocity G (Z u) ia.1 ia.2 - velocity U (Y u) ia.1 ia.2
  let w := fun ia : ι × Axis => W ia.1
  have hb := speed_pos hk h.cost
  have hd : 0 ≤ 2*K*P := mul_nonneg (by positivity) h.cost
  have hs : 2*K*P ≤ speed K P/2 := by unfold speed; linarith
  have hh : ∀ M, 0 ≤ M → ∀ u, 0 ≤ u → (∀ j, ‖f u j‖ ≤ M*Real.exp (speed K P*u)*w j) →
      ∀ j, ‖g u j‖ ≤ (2*K*P+2*K*P*M)*Real.exp (speed K P*u)*w j := by
    intro M hm u hu hw j
    apply (velocity_difference h hk (mul_nonneg hm (Real.exp_pos _).le) hg hc
      (hz.unit u) (hy.unit u) (fun l b => hw (l,b)) j.1 j.2).trans
    have hx := Real.one_le_exp_iff.mpr (mul_nonneg hb.le hu)
    dsimp only [w]
    linarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg hd (h.positive j.1).le)]
  have hx := weighted_paths (Z:=f) (F:=g) (W:=w) (fun j => h.positive j.1) le_rfl
    hb hd hd hs (fun j u => (hz.deriv j.1 j.2 u).sub (hy.deriv j.1 j.2 u))
    (fun j => (hz.continuous_velocity j.1 j.2).sub (hy.continuous_velocity j.1 j.2))
    (fun j => by simp [f,h0]) hh ht (i,a)
  apply hx.trans
  rw [zero_add,mul_assoc _ (Real.exp _)]
  exact mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le (h.positive i).le)
    (by rw [←mul_div_assoc,div_le_iff₀ hb]; linarith)

theorem Motion.bracket (h : Profile F W P) (hk : 0 ≤ K)
    (hg : Majorized G F K) (hz : Motion G Z) (v : T)
    (h0 : ∀ i a, ‖WaveQuantum.bracket (Z 0 i a) v‖ ≤ 2*W i)
    (ht : 0 ≤ t) (i : ι) (a : Axis) :
    ‖WaveQuantum.bracket (Z t i a) v‖ ≤ 4*Real.exp (speed K P*t)*W i := by
  let f := fun u (ia : ι × Axis) => WaveQuantum.bracket (Z u ia.1 ia.2) v
  let g := fun u (ia : ι × Axis) => WaveQuantum.bracket (velocity G (Z u) ia.1 ia.2) v
  let w := fun ia : ι × Axis => W ia.1
  have hb := speed_pos hk h.cost
  have hd : 0 ≤ 2*K*P := mul_nonneg (by positivity) h.cost
  have hs : 2*K*P ≤ speed K P/2 := by unfold speed; linarith
  have hh : ∀ M, 0 ≤ M → ∀ u, 0 ≤ u → (∀ j, ‖f u j‖ ≤ M*Real.exp (speed K P*u)*w j) →
      ∀ j, ‖g u j‖ ≤ (0+2*K*P*M)*Real.exp (speed K P*u)*w j := by
    intro M hm u _ hw j
    apply (velocity_bracket h hk (mul_nonneg hm (Real.exp_pos _).le) hg (hz.unit u) v
      (fun l b => hw (l,b)) j.1 j.2).trans
    exact le_of_eq (by dsimp only [w]; ring)
  have hf (j : ι × Axis) (u : ℝ) : HasDerivAt (fun r => f r j) (g u j) u := by
    have hh' := hz.deriv j.1 j.2 u
    exact (hh'.mul_const v).sub (hh'.const_mul v)
  have hc (j : ι × Axis) : Continuous (fun u => g u j) := by
    have hh' := hz.continuous_velocity j.1 j.2
    exact (hh'.mul continuous_const).sub (continuous_const.mul hh')
  have hx := weighted_paths (Z:=f) (F:=g) (W:=w) (fun j => h.positive j.1)
    (by norm_num : (0:ℝ) ≤ 2) hb le_rfl hd hs hf hc (fun j => h0 j.1 j.2) hh ht (i,a)
  norm_num only [zero_div,add_zero,show (2:ℝ)*2=4 by norm_num] at hx
  exact hx

variable [StarRing T] [CStarRing T] [StarModule ℂ T] {s : ℝ}

theorem Physical.motion (h : Physical s A) (hg : Symmetric G) :
    Motion G (solution s G A) :=
  ⟨fun u i a => h.norm hg u i a,fun i a u => h.derivative hg u i a⟩

end Spin
end Squeezing.WaveQuantum
