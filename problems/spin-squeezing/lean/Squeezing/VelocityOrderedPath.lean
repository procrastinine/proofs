module

public import Squeezing.VelocityTangentIdentity

@[expose] public section

/-!
# Families of ordered averages on a growing time interval

Only the initial radius concentrates. The observable and its adjoint have
bounded local expansions, and t tends to infinity while t/R tends to zero.
Here R is the square root of the measured volume.
-/

noncomputable section
namespace Squeezing.Velocity
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum RotationSpectrum.Radius Filter
open scoped Topology

section Finite

variable {N k : ℕ} {H A B : Op N} {β C K R : ℝ}

theorem thermal_neg (h : H.toLinearMap.IsSymmetric) : thermal H (-A) β = thermal H A β := by
  obtain ⟨b,E,he⟩ := eigenbasis _ h
  rw [thermal_eq_norm he,map_neg,norm_neg,thermal_eq_norm he]

theorem work_sub (h : H.toLinearMap.IsSymmetric) :
    work H (A-B) β ≤ work H A β + work H B β := by
  have he : comm H (A-B) = comm H A - comm H B := by
    change H*(A-B)-(A-B)*H = H*A-A*H-(H*B-B*H)
    rw [mul_sub,sub_mul,sub_sub_sub_comm]
  rw [work,he,work,work]
  linarith only [norm_sub_le A B,thermal_sub (A:=comm H A) (B:=comm H B) (β:=β) h]

theorem average_work (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) :
    work H A β ≤ C + localRate k K C :=
  add_le_add (Expansion.norm a) ((thermal_le_norm h).trans (Expansion.norm (a.deriv e)))

theorem radius_work (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2)) :
    work H (1-star A*A) β ≤ 1 + (2*C*C + localRate (k+k) K (2*C*C)) :=
  (work_sub h).trans (add_le_add (work_one h)
    (average_work h (e.grow (by omega) le_rfl le_rfl) (b.mul a)))

theorem radius_norm (a : Average A k C (R^2)) (b : Average (star A) k C (R^2)) :
    ‖1-star A*A‖ ≤ 1 + 2*C*C :=
  (norm_sub_le _ _).trans (add_le_add norm_one.le (Expansion.norm (b.mul a)))

theorem reverse_radius (h : H.toLinearMap.IsSymmetric)
    (a : Average A k C (R^2)) (b : Average (star A) k C (R^2)) :
    thermal H (1-A*star A) β ≤ thermal H (1-star A*A) β + 2*k*C*C/R^2 := by
  have he : 1-A*star A = (1-star A*A)+comm (star A) A := by
    change 1-A*star A = (1-star A*A)+(star A*A-A*star A)
    abel
  rw [he]
  exact (thermal_add h).trans (add_le_add_right ((thermal_le_norm h).trans (b.small a)) _)

end Finite

variable {α : Type*} {l : Filter α} {N : α → ℕ}
  {H A U V : ∀ i, Op (N i)} {R t x y : α → ℝ} {k : ℕ} {β K C M : ℝ}

theorem thermal_add_limit (h : ∀ i, (H i).toLinearMap.IsSymmetric)
    (hu : Tendsto (fun i => thermal (H i) (U i) β) l (𝓝 0))
    (hv : Tendsto (fun i => thermal (H i) (V i) β) l (𝓝 0)) :
    Tendsto (fun i => thermal (H i) (U i + V i) β) l (𝓝 0) := by
  have hb := hu.add hv
  rw [add_zero] at hb
  exact squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg)
    (Eventually.of_forall fun i => thermal_add (h i)) hb

theorem thermal_smul_limit (h : ∀ i, (H i).toLinearMap.IsSymmetric) (z : ℂ)
    (hu : Tendsto (fun i => thermal (H i) (U i) β) l (𝓝 0)) :
    Tendsto (fun i => thermal (H i) (z • U i) β) l (𝓝 0) := by
  have hv := hu.const_mul ‖z‖
  rw [mul_zero] at hv
  exact hv.congr fun i => (thermal_smul (h i)).symm

structure OrderedPath (l : Filter α) (H A : ∀ i, Op (N i))
    (R t : α → ℝ) (k : ℕ) (K C β : ℝ) : Prop where
  hermitian : ∀ i, (H i).toLinearMap.IsSymmetric
  temp : 0 < β
  scale : ∀ i, 0 < R i
  energy : ∀ᶠ i in l, Expansion (H i) k K (K*N i)
  average : ∀ᶠ i in l, Average (A i) k C (R i^2)
  adjoint : ∀ᶠ i in l, Average (star (A i)) k C (R i^2)
  order : Tendsto (fun i => thermal (H i) (1-star (A i)*A i) β) l (𝓝 0)
  waiting : Tendsto t l atTop
  early : Tendsto (fun i => t i/R i) l (𝓝 0)

namespace OrderedPath

variable (p : OrderedPath l H A R t k K C β)
include p

theorem time : ∀ᶠ i in l, 0 < t i := p.waiting.eventually (eventually_gt_atTop 0)

theorem spacing : Tendsto (fun i => 1/R i) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun i => one_div_nonneg.mpr (p.scale i).le)
    ?_ p.early
  exact (p.waiting.eventually (eventually_ge_atTop 1)).mono fun i hi =>
    div_le_div_of_nonneg_right hi (p.scale i).le

theorem small_bracket : Tendsto (fun i => 2*k*C*C/R i^2) l (𝓝 0) := by
  have hh := (p.spacing.pow 2).const_mul (2*k*C*C)
  simpa only [div_pow,one_pow,mul_one_div,zero_pow (by decide : 2 ≠ 0),mul_zero] using hh

theorem reverse_order :
    Tendsto (fun i => thermal (H i) (1-A i*star (A i)) β) l (𝓝 0) := by
  have hh := p.order.add p.small_bracket
  rw [add_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => thermal_nonneg) ?_ hh
  filter_upwards [p.average,p.adjoint] with i ai bi
  exact reverse_radius (p.hermitian i) ai bi

theorem reversed : OrderedPath l H (fun i => star (A i)) R t k K C β := by
  refine ⟨p.hermitian,p.temp,p.scale,p.energy,p.adjoint,?_,?_,p.waiting,p.early⟩
  · simpa only [star_star] using! p.average
  simpa only [star_star] using! p.reverse_order

theorem speed :
    ∀ᶠ i in l, Speed (H i) (jump (H i) (A i) (R i) (t i)) β (speedCost k K (2*C) β) := by
  filter_upwards [p.energy,p.average,p.adjoint,p.time] with i ei ai bi ti
  exact jump_speed (p.hermitian i) ei ai bi (p.scale i) p.temp ti

theorem radial_left : Tendsto (fun i => thermal (H i)
    (jump (H i) (A i) (R i) (t i)*(1-star (A i)*A i)) β) l (𝓝 0) := by
  refine Speed.left_limit (M:=1+(2*C*C+localRate (k+k) K (2*C*C))) p.speed ?_ p.order
  filter_upwards [p.energy,p.average,p.adjoint] with i ei ai bi
  exact radius_work (p.hermitian i) ei ai bi

theorem radial_right : Tendsto (fun i => thermal (H i)
    ((1-translate (H i) (A i) (t i)*star (translate (H i) (A i) (t i)))*
      jump (H i) (A i) (R i) (t i)) β) l (𝓝 0) := by
  have he (i) : 1-translate (H i) (A i) (t i)*star (translate (H i) (A i) (t i)) =
      translate (H i) (1-A i*star (A i)) (t i) := by
    rw [translate_sub,translate_one (p.hermitian i),translate_mul (p.hermitian i),translate_star]
  simp only [he]
  refine Speed.right_limit (M:=1+2*C*C) p.speed ?_ ?_
  · filter_upwards [p.average,p.adjoint] with i ai bi
    refine (translate_norm (p.hermitian i)).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add norm_one.le (Expansion.norm (ai.mul bi)))
  exact p.reverse_order.congr fun i => (translate_thermal (p.hermitian i)).symm

end OrderedPath
end Squeezing.Velocity
