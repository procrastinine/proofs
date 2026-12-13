module

public import Squeezing.GraphEnergySharpQuadratic
public import Squeezing.GraphEnergyMeanGap

@[expose] public section

/-!
# Stability under a centered perturbation

We track the energy of the nonconstant part of any real vector. This
allows a signed perturbation to use a fraction of the gap without changing
the coefficient of the uniform spin.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {T U P : Mat N} {D E a b c J K δ η : ℝ}

theorem quad_add (T U : Mat N) (x : Fin N → ℝ) :
    quad (T+U) x = quad T x + quad U x := by
  simp only [quad,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem quad_scale (T : Mat N) (a : ℝ) (x : Fin N → ℝ) :
    quad (a • T) x = a*quad T x := by
  simp only [quad,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem quad_uniform (x : Fin N → ℝ) :
    quad (uniform N) x = (N:ℝ)⁻¹*(∑ i, x i)^2 := by
  simp only [quad,uniform_apply,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem mass_upper (x : Fin N → ℝ) : centeredMass x ≤ ∑ i, x i ^ 2 := by
  rw [centeredMass,quad_uniform]
  exact sub_le_self _ (by positivity)

theorem stiff_of_bound (h : ∀ x : Fin N → ℝ,
    quad T x ≤ J * (∑ i, x i ^ 2) - δ * centeredMass x) : Stiff T J δ := by
  intro x
  have hs := h x
  rw [centeredMass] at hs
  rw [sub_eq_add_neg,←neg_smul,quad_add,quad_scale]
  linarith only [hs]

theorem Stiff.add (h : Stiff T J δ) (k : Stiff U K η) :
    Stiff (T+U) (J+K) (δ+η) := by
  apply stiff_of_bound
  intro x
  rw [quad_add]
  linarith only [h.bound x,k.bound x]

theorem Stiff.weaken (h : Stiff T J δ) (hn : 0 < N) (he : η ≤ δ) :
    Stiff T J η := by
  apply stiff_of_bound
  intro x
  linarith only [h.bound x,mul_le_mul_of_nonneg_right he (centeredMass_nonneg hn x)]

theorem stiff_scaled (hg : Gap P c) (hn : 0 < N) (ha : 0 ≤ a) (hu : a ≤ J) :
    Stiff (a • P) J (J*min c 1) := by
  have hh : Stiff P 1 c := top_of_psd hg
  have ht := hh.weaken hn (min_le_left c 1)
  apply stiff_of_bound
  intro x
  rw [quad_scale]
  have hx : 0 ≤ (∑ i, x i ^ 2) - min c 1*centeredMass x := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_right c 1) (centeredMass_nonneg hn x),
      mass_upper x]
  linarith only [mul_le_mul_of_nonneg_left (ht.bound x) ha,mul_le_mul_of_nonneg_right hu hx]

theorem Centered.mono (h : Centered T D) (he : D ≤ E) : Centered T E :=
  ⟨local_mono h.toLocal he,h.center⟩

theorem Centered.scale (h : Centered T D) (a : ℝ) : Centered (a • T) (|a| * D) := by
  refine ⟨⟨h.symm.smul a,fun i => ?_⟩,fun i => ?_⟩
  · simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.row i) (abs_nonneg _)
  simp only [Matrix.smul_apply,smul_eq_mul,←Finset.mul_sum,h.center,mul_zero]

theorem Centered.neg (h : Centered T D) : Centered (-T) D := by
  simpa using h.scale (-1)

theorem Centered.add (h : Centered T D) (k : Centered U E) : Centered (T+U) (D+E) := by
  refine ⟨⟨h.symm.add k.symm,fun i => ?_⟩,fun i => ?_⟩
  · simp only [Matrix.add_apply]
    refine (Finset.sum_le_sum fun j _ => abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (h.row i) (k.row i)
  simp only [Matrix.add_apply,Finset.sum_add_distrib,h.center,k.center,add_zero]

theorem Centered.square (h : Centered T D) (hd : 0 ≤ D) : Centered (T^2) (D^2) := by
  refine ⟨⟨?_,fun i => ?_⟩,fun i => ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_pow,h.symm.eq]
  · simp only [sq,Matrix.mul_apply]
    refine (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    simp only [abs_mul,←Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h.row j) (abs_nonneg _)).trans ?_
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row i) hd
  simp only [sq,Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,h.center,mul_zero,Finset.sum_const_zero]

theorem local_top (h : Local T D) : Top T D := by
  intro x
  have hm (i j) : T i j*(x i*x j) ≤ (|T i j| * x i^2+|T j i| * x j^2)/2 := by
    rw [h.symm.apply i j]
    have he : T i j*(x i*x j) ≤ |T i j| * |x i*x j| := by
      rw [←abs_mul]
      exact le_abs_self _
    have hu : |x i*x j| ≤ (x i^2+x j^2)/2 := by
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (x i+x j)],
        by linarith only [sq_nonneg (x i-x j)]⟩
    linarith only [he,mul_le_mul_of_nonneg_left hu (abs_nonneg (T i j))]
  have hr : ∑ i, ∑ j, |T i j| * x i ^ 2 ≤ D * ∑ i, x i^2 := by
    simp only [←Finset.sum_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h.row i) (sq_nonneg _)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hm i j).trans ?_
  simp only [←Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => |T j i| * x j ^ 2)]
  linarith only [hr]

theorem Centered.shift (h : Centered T D) (x : Fin N → ℝ) (a : ℝ) :
    quad T (fun i => x i-a) = quad T x := by
  have ha : (∑ i, ∑ j, T i j*(x i*a)) = 0 := by
    simp only [←Finset.sum_mul,h.center,zero_mul,Finset.sum_const_zero]
  have hb : (∑ i, ∑ j, T i j*(a*x j)) = 0 := by
    rw [Finset.sum_comm]
    apply Eq.trans _ ha
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      by rw [h.symm.apply i j,mul_comm a]
  have hc : (∑ i, ∑ j, T i j*(a*a)) = 0 := by
    simp only [←Finset.sum_mul,h.center,zero_mul,Finset.sum_const_zero]
  simp only [quad,sub_mul,mul_sub,Finset.sum_sub_distrib,ha,hb,hc,sub_zero]

theorem Centered.stiff (h : Centered T D) (hn : 0 < N) : Stiff T 0 (-D) := by
  apply stiff_of_bound
  intro x
  rw [centeredMass_eq hn,zero_mul,neg_mul,zero_sub,neg_neg,←h.shift x ((N:ℝ)⁻¹ * ∑ j, x j)]
  exact local_top h.toLocal _

end Squeezing.GraphEnergy.Sharp
