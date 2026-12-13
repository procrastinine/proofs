module

public import Kpz.Profile.WaveSchurSmooth
public import Kpz.Profile.WaveSchurPrimitive
public import Kpz.Profile.WaveSchurDistribution

/-!
# A normalization fixed by the scalar evolution
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Real
open scoped Topology

namespace Kpz.Profile.Schur.Axis

open HalfLine

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


/-- Integrated reflection coefficient in the moving basis. -/
def accum (b : ℝ → ℕ → ℝ) (i : ℕ) := primitive (fun t => b t i)

def scale (b : ℝ → ℕ → ℝ) (L : ℝ) := exp (-accum b 1 L)

lemma positive_scale (b : ℝ → ℕ → ℝ) (L : ℝ) : 0 < scale b L := exp_pos _

lemma scale_zero (b : ℝ → ℕ → ℝ) : scale b 0 = 1 := by simp [scale,accum,primitive]

lemma V_zero (a : ℕ → ℝ) (L c : ℝ) (n : ℕ) : V a L c n 0 = X a L c n 0 := by
  simp only [V,X,exp_zero,Complex.ofReal_one]
  rw [reversal a L c one_ne_zero,inv_one,one_mul]

lemma product_zero (a : ℕ → ℝ) (L c : ℝ) (n : ℕ) :
    P a L c 0 n = X a L c n 0 ^ 2 := by
  rw [P,Y,exp_zero,one_mul,V_zero,sq]

include h hL

lemma accum_deriv (i : ℕ) : HasDerivAt (accum b i) (b L i) L :=
  primitive_deriv (fun _ ht => (c_deriv h ht i).continuousWithinAt) hL

lemma scale_deriv : HasDerivAt (scale b) (-b L 1 * scale b L) L :=
  (accum_deriv h hL 1).neg.exp.congr_deriv (mul_comm _ _)

lemma X_step (c : ℝ) (n : ℕ) :
    X (b L) L c (n+1) 0 = X (b L) L c n 0 * (1+b L (n+1)) / radius (b L) n := by
  have he := first h hL c 0 n
  rw [exp_zero,V_zero] at he
  rw [eq_div_iff (h.radius_pos hL n).ne',mul_comm,he]
  ring

omit h hL in
lemma X_zero_initial (a : ℕ → ℝ) (L c : ℝ) : X a L c 0 0 = c * exp (-L) := by
  rw [initial_X,exp_zero,inv_one]
  congr 2
  ring

omit hL in
lemma at_origin (n : ℕ) : X (b 0) 0 (scale b 0) n 0 = 1 := by
  induction n with
  | zero => simp [initial_X,scale_zero]
  | succ n ih => rw [X_step h le_rfl,ih]; simp [radius,h.initial]

lemma coordinate_deriv (n : ℕ) :
    HasDerivWithinAt (fun t => X (b t) t (scale b t) n 0)
      (-(b L n+b L (n+1))*X (b L) L (scale b L) n 0) (Ici 0) L := by
  induction n with
  | zero =>
    have he := (scale_deriv h hL).mul (hasDerivAt_id' L).neg.exp
    refine (he.hasDerivWithinAt.congr (fun t _ => X_zero_initial (b t) t _) (X_zero_initial (b L) L _)).congr_deriv ?_
    simp only [h.boundary L hL,X_zero_initial (b L) L,Pi.neg_apply]
    ring
  | succ n ih =>
    have hr := (h.radius_pos hL n).ne'
    have he := (ih.mul ((h.deriv L hL n).const_add 1)).div (u_deriv h hL n) hr
    refine (he.congr (fun t ht => X_step h ht (scale b t) n) (X_step h hL _ n)).congr_deriv ?_
    rw [X_step h hL]
    simp only [Pi.mul_apply,slopeU,velocity]
    field_simp
    ring


theorem zero_coordinate (n : ℕ) :
    X (b L) L (scale b L) n 0 = exp (-(accum b n L + accum b (n+1) L)) := by
  let F := fun t => X (b t) t (scale b t) n 0 * exp (accum b n t + accum b (n+1) t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt F 0 (Ici 0) t := by
    have hd := ((accum_deriv h ht n).add (accum_deriv h ht (n+1))).exp.hasDerivWithinAt
      (s:=Ici (0:ℝ))
    refine ((coordinate_deriv h ht n).mul hd).congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hf := constant hd hL
  dsimp only [F] at hf
  rw [at_origin h,show accum b n 0 = 0 by simp [accum,primitive],
    show accum b (n+1) 0 = 0 by simp [accum,primitive],add_zero,exp_zero,one_mul] at hf
  rw [exp_neg]
  exact eq_inv_of_mul_eq_one_left hf

theorem accum_limit : Tendsto (fun n => accum b n L) atTop (𝓝 0) := by
  have hh := (summable_pow_div_factorial (2*L)).tendsto_atTop_zero.mul_const ‖L‖
  rw [zero_mul] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hh
  intro n
  have h₁ := (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (s:=Icc 0 L) (f:=accum b n) (f':=fun t => b t n) (C:=(2*L)^n / n.factorial)
    (fun _ ht => (accum_deriv h ht.1 n).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact (h.factorial ht.1 n).trans (by have h₀ := ht.1; have h₂ := ht.2; gcongr))
    (left_mem_Icc.mpr hL) (right_mem_Icc.mpr hL)
  rw [show accum b n 0 = 0 by simp [accum,primitive],sub_zero,sub_zero] at h₁
  exact h₁

theorem normalization : K (b L) L (scale b L) 0 0 = 1 := by
  have hd := accum_limit h hL
  have hu := (continuous_exp.continuousAt.tendsto.comp
    (hd.add (hd.comp (tendsto_add_atTop_nat 1))).neg).pow 2
  simp only [add_zero,neg_zero,exp_zero,one_pow] at hu
  refine tendsto_nhds_unique (cumulative_limit h hL (scale b L) 0) (hu.congr ?_)
  intro n
  rw [product_zero,zero_coordinate h hL]
  rfl

end Kpz.Profile.Schur.Axis
