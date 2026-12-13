module

public import Squeezing.WeightedWindow

@[expose] public section

/-!
# Passivity with a charge filter
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

open GibbsSymmetry
open QuarticThermal.Distance

def biasedLog (A : Op N) (h : ℝ) :=
  ((2*h:ℝ):ℂ) • A - ((N*Real.log (2*Real.cosh h):ℝ):ℂ) • (1:Op N)

theorem log_frame (N : ℕ) (hp : 0 < p) (hu : p < 1) :
    Nonempty (ProductEnergy.Frame (state N p 0) (biasedLog (jx N) (Real.artanh p))) := by
  have hh := product_frame N (Real.artanh p)
  rw [Real.tanh_artanh (show p ∈ Set.Ioo (-1) 1 from ⟨by linarith only [hp],hu⟩)] at hh
  exact ⟨hh⟩

theorem frame_cap (d : ProductEnergy.Frame σ L) : Capped L 0 := by
  let : Nonempty d.ι := by
    by_contra! h
    have hh := d.sum
    simp at hh
  rw [capped_iff d.log_symmetric d.log_eigen,Real.exp_zero]
  simp only [partition,boltzmann,neg_neg,one_mul,Real.exp_log (d.pos _),d.sum,le_refl]

theorem turn (N : ℕ) (t : ℝ) : rot (N:=N) t ∈ unitary (Op N) := by
  have hu : star (rot t) * (rot t : Op N) = 1 := by
    apply element_ext
    intro x y
    rw [element,element,one_apply_eq_self,ContinuousLinearMap.star_eq_adjoint]
    change ⟪_,ContinuousLinearMap.adjoint (rot t) (rot t _)⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right,rot_inner]
  have hr : (rot t : Op N)*rot (-t)=1 := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [neg_neg] using! rot_inverse (-t) v
  have he : star (rot t : Op N) = rot (-t) :=
    by rw [←mul_one (star (rot t : Op N)),←hr,←mul_assoc,hu,one_mul]
  exact Unitary.mem_iff.mpr ⟨hu,by rw [he,hr]⟩

theorem rotated (N : ℕ) (t : ℝ) :
    evolve (rot t) (jx N) = spin (Real.cos t) (Real.sin t) 0 := by
  have he : spin (Real.cos t) (Real.sin t) 0 * rot t = rot t * jx N := by
    apply ContinuousLinearMap.ext
    intro v
    simpa only [mul_one,mul_zero,sub_zero,add_zero,spin_x] using! spin_rotate t 1 0 0 v
  rw [evolve,←he,mul_assoc,(Unitary.mem_iff.mp (turn N t)).2,mul_one]

theorem move_log (hu : U ∈ unitary (Op N)) (A : Op N) (h : ℝ) :
    evolve U (biasedLog A h) = biasedLog (evolve U A) h := by
  rw [biasedLog,biasedLog,evolve,evolve,mul_sub,sub_mul,mul_scalar,mul_scalar,scalar_mul,
    scalar_mul,mul_one,(Unitary.mem_iff.mp hu).2]

theorem filter (d : ProductEnergy.Frame σ (biasedLog A h))
    (hr : R ∈ unitary (Op N)) (hf : F.toLinearMap.IsSymmetric)
    (hn : ‖F‖ ≤ 1) :
    2*h*(mean σ (F*evolve R A*F) - mean σ (F^2*A)) ≤ 1 := by
  have e := d.transport hr
  rw [move_log hr] at e
  have hh := WeightedTorque.test d hf e.log_symmetric (frame_cap e) 0
  rw [sub_zero,Real.exp_zero,one_mul,Complex.ofReal_zero,zero_smul ℂ (1 : Op N),add_zero,
    biasedLog,biasedLog,mul_sub,mul_sub,sub_mul,mul_scalar,mul_scalar,mul_scalar,mul_scalar,
    scalar_mul,scalar_mul,mul_one,mul_one,mean_sub,mean_sub,mean_scale,mean_scale,mean_scale,
    mean_scale,sq] at hh
  rw [sq F]
  linarith only [hh,pow_le_pow_left₀ (norm_nonneg F) hn 2]

theorem artanh_lower (hp : 0 < p) (hu : p < 1) : p ≤ Real.artanh p := by
  have h := inverseTemp_ordered zero_lt_one hp hu
  rw [inverseTemp,one_mul,mul_one,lt_div_iff₀ hp] at h
  linarith only [h]

theorem filter_cost (d : ProductEnergy.Frame σ (biasedLog A (Real.artanh p)))
    (hp : 0 < p) (hu : p < 1) (hr : R ∈ unitary (Op N)) (hf : F.toLinearMap.IsSymmetric)
    (hn : ‖F‖ ≤ 1) :
    mean σ (F*evolve R A*F) ≤ mean σ (F^2*A) + 1/(2*p) := by
  have hh := filter d hr hf hn
  have ha := artanh_lower hp hu
  rw [add_comm,←sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  rcases le_total (mean σ (F*evolve R A*F) - mean σ (F^2*A)) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans zero_le_one
  linarith only [mul_le_mul_of_nonneg_right ha h,hh]


theorem rotated_axes (N : ℕ) :
    evolve (rot (Real.pi/2)) (jx N) = jy N ∧
    evolve (rot (-(Real.pi/2))) (jx N) = -jy N := by
  rw [rotated,rotated,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two,
    spin_plane,spin_plane,jy]
  exact ⟨rfl,by rw [HybridCasimir.transverse_split N (-1) 0,Complex.ofReal_zero,
    Complex.ofReal_neg,Complex.ofReal_one,zero_smul ℂ (jz N),add_zero,neg_smul (1:ℂ) (transverse N 1 0),one_smul ℂ (transverse N 1 0)]⟩

theorem undo (hu : U ∈ unitary (Op N)) (t : ℝ) :
    rot t * star U ∈ unitary (Op N) ∧
      evolve (rot t * star U) (evolve U (jx N)) = evolve (rot t) (jx N) := by
  have hs : star U ∈ unitary (Op N) := by
    obtain ⟨h₁,h₂⟩ := Unitary.mem_iff.mp hu
    rw [Unitary.mem_iff,star_star]
    exact ⟨h₂,h₁⟩
  refine ⟨(unitary (Op N)).mul_mem (turn N t) hs,?_⟩
  rw [←evolve_product,mul_assoc,(Unitary.mem_iff.mp hu).1,mul_one]

theorem filter_y (hu : U ∈ unitary (Op N)) (hp : 0 < p) (hb : p < 1)
    (hf : F.toLinearMap.IsSymmetric) (hn : ‖F‖ ≤ 1) :
    let η := evolve U (state N p 0)
    |mean η (F*jy N*F)| ≤ mean η (F^2*evolve U (jx N)) + 1/(2*p) := by
  obtain ⟨d⟩ := log_frame N hp hb
  have e := d.transport hu
  rw [move_log hu] at e
  have hj (t : ℝ) := filter_cost e hp hb (undo hu t).1 hf hn
  have h₁ := hj (Real.pi/2)
  have h₂ := hj (-(Real.pi/2))
  rw [(undo hu _).2,(rotated_axes N).1] at h₁
  rw [(undo hu _).2,(rotated_axes N).2,mul_neg F (jy N),neg_mul (F*jy N) F] at h₂
  have he (ρ A : Op N) : mean ρ (-A) = -mean ρ A := by
    rw [mean,mul_neg ρ A,trace_negative,Complex.neg_re]; rfl
  rw [he] at h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

end Squeezing.ChargeLimit
