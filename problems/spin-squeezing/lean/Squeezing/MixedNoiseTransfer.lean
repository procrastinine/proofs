module

public import Squeezing.MixedNoiseObstruction
public import Squeezing.MixedLimit

@[expose] public section

/-!
# Transferring a physical readout through the Gaussian channel

In units with axial second moment one, uncertainty forces the squared
$Y$ component of every readout of cost $q$ to be at most $q$.
Consequently a bound on the cost already controls the direction
needed to transfer the readout, without any hypothesis on the shear.
-/

noncomputable section
namespace Squeezing.MixedNoise

open ChainOperators Conjecture Mixed
open scoped NNReal

variable {N : ℕ} {ρ : Op N} {p V B u v q r w : ℝ}

theorem direction_bound (hp : p ≠ 0) (hd : p^2 ≤ V-B^2)
    (hw : V*u^2 + 2*B*u*v + v^2 ≤ q*p^2) : u^2 ≤ q := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hp)
  linear_combination u^2*hd + hw + sq_nonneg (B*u+v)

theorem secondY_upper (hN : 0 < N) (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (d : ℝ≥0) :
    secondY (common d ρ) ≤ Real.exp (-(d:ℝ))*secondY ρ + N*(d:ℝ) := by
  obtain ⟨_,_,hx,_,hy⟩ := density_bounds hN hρ ht
  have hd : 0 ≤ (d:ℝ) := d.2
  have he : 0 ≤ 1 - Real.exp (-(2*(d:ℝ))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  rw [average_secondY]
  calc
    _ ≤ Real.exp (-(d:ℝ))*secondY ρ + N*(1-Real.exp (-(d:ℝ))) := by
      have ht := mul_le_mul_of_nonneg_left hx (div_nonneg he (by norm_num : (0:ℝ) ≤ 2))
      rw [←attenuation_four] at ht ⊢
      linear_combination ht + ((1-Real.exp (-(d:ℝ)))^2/2)*hy
    _ ≤ _ := by
      linear_combination (N:ℝ)*Real.add_one_le_exp (-(d:ℝ))

theorem normalize_direction (hr : 0 < r) (hr' : r ≤ 1) (he : u^2+v^2 = 1) :
    ∃ L : ℝ, 0 < L ∧ r^2 ≤ L^2 ∧ (u/L)^2 + (r*v/L)^2 = 1 := by
  have h : r^2 ≤ u^2+(r*v)^2 := by
    linear_combination u^2 * pow_le_one₀ hr.le hr' (n:=2) - r^2*he
  have hp := (sq_pos_of_pos hr).trans_le h
  refine ⟨Real.sqrt (u^2+(r*v)^2),Real.sqrt_pos.mpr hp,?_,?_⟩
  · rwa [Real.sq_sqrt hp.le]
  · rw [div_pow,div_pow,←add_div,Real.sq_sqrt hp.le,div_self hp.ne']

theorem transfer_axis (hp : p ≠ 0) (hd : p^2 ≤ V-B^2)
    (hr : 0 < r) (hr' : r ≤ 1) (hw : 0 ≤ w) (he : u^2+v^2 = 1)
    (ha : V*u^2 + 2*B*u*v + v^2 ≤ q*p^2)
    {W : ℝ} (hW : W ≤ r^2*V+w) :
    ∃ u' v' : ℝ, u'^2 + v'^2 = 1 ∧
      W*u'^2 + 2*(r*B)*u'*v' + v'^2 ≤
        (q/r^2 + w*q/((r^2)^2*p^2)) * (r*p)^2 := by
  have hu := direction_bound hp hd ha
  have hq := (sq_nonneg _).trans hu
  obtain ⟨L,hL,hL',hunit⟩ := normalize_direction hr hr' he
  refine ⟨u/L,r*v/L,hunit,?_⟩
  calc
    _ = (W*u^2 + 2*(r*B)*u*(r*v) + (r*v)^2)/L^2 := by field_simp
    _ ≤ (r^2*q*p^2+w*q)/L^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linear_combination u^2*hW + r^2*ha + w*hu
    _ ≤ (r^2*q*p^2+w*q)/r^2 := div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos hr) hL'
    _ = _ := by field_simp

theorem general_upper (hN : 0 < N) (hρ : 0 ≤ ρ) (ht : basisTrace ρ = 1)
    (hy : mean ρ (jy N) = 0) (hz : mean ρ (jz N) = 0)
    (hq : mean ρ ((jz N)^2) = N/4) (hw : Witness ρ q) (d : ℝ≥0) :
    Witness (common d ρ)
      (q/Real.exp (-(d:ℝ)) + N*(d:ℝ)*q/(Real.exp (-(d:ℝ))^2*magnetization ρ^2)) := by
  have hy' : mean (common d ρ) (jy N) = 0 := average_plane hy hz d 1 0
  have hz' : mean (common d ρ) (jz N) = 0 := by
    rw [←PathQuench.transverse_z,average_plane hy hz]
  have hq' : secondZ (common d ρ) = 1 := by rw [average_secondZ,secondZ_eq hN hq]
  obtain ⟨hp,u,v,he,ha⟩ := (witness_plane hN hy hz (secondZ_eq hN hq)).mp hw
  have hr : 0 < attenuation d := Real.exp_pos _
  rw [witness_plane hN hy' hz' hq',average_cross,average_magnetization hy,←attenuation_sq]
  refine ⟨mul_ne_zero hr.ne' hp,?_⟩
  apply transfer_axis hp (uncertainty hN hρ hq) hr (attenuation_le_one d.2)
    (by positivity) he ha
  rw [attenuation_sq]
  exact secondY_upper hN hρ ht d

end Squeezing.MixedNoise
