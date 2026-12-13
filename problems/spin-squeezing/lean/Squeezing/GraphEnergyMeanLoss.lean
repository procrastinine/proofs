module

public import Squeezing.GraphEnergyMeanRadius

@[expose] public section

/-!
# Concentration of the spin quantum number

With spin length s, the Casimir eigenvalue is s(s+1). The elementary
comparison between these quantities gives convergence of the fourth
centered moment of the spin density, including at zero radius.
-/

noncomputable section
namespace Squeezing.GraphEnergy.MeanField
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal
  Mixed MixedNoise
open scoped InnerProductSpace

open GraphDynamics GraphSpin Filter
open scoped Topology
variable {N l : ℕ} {m : ℝ} {ρ : Op N}

def lossError (N : ℕ) (m : ℝ) :=
  loss N - (((N:ℝ)*(1/2-m):ℝ):ℂ) • (1:Op N)

theorem lossError_symm (N : ℕ) (m : ℝ) : (lossError N m).toLinearMap.IsSymmetric :=
  (weight_symm N Nat.cast).sub (scalar_symmetric (self_one N) _)

theorem self_square {A : Op N} (h : A.toLinearMap.IsSymmetric) :
    (A^2).toLinearMap.IsSymmetric := by
  intro v w
  exact (h (A v) w).trans (h v (A w))

theorem loss_P (l : ℕ) (m : ℝ) (v : Space N) :
    P N l (lossError N m v) = ((N*m-spin N l:ℝ):ℂ) • P N l v := by
  rw [lossError,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,loss,P_weight,
    ←sub_smul,←Complex.ofReal_sub,spin]
  congr 2
  ring

theorem spinError_P (l : ℕ) (m : ℝ) (v : Space N) :
    P N l (spinError N m v) = ((value N l-(N:ℝ)^2*m^2:ℝ):ℂ) • P N l v := by
  rw [spinError,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul,←mul_apply_eq_comp,
    P_casimir,smul_apply,←sub_smul,←Complex.ofReal_sub]

theorem loss_elementary {s a n : ℝ} (hs : 0 ≤ s) (hn : s ≤ n/2) (ha : 0 ≤ a) :
    (a-s)^4 ≤ 2*(s*(s+1)-a^2)^2 + n^2/2 := by
  have hx : (a-s)^2 ≤ (a+s)^2 := by nlinarith only [mul_nonneg hs ha]
  have hy := mul_le_mul_of_nonneg_left hx (sq_nonneg (a-s))
  have hz := (sq_le_sq₀ hs (hs.trans hn)).mpr hn
  linarith only [hy,hz,sq_nonneg (s*(s+1)-a^2+s)]

theorem loss_fourth_form (hm : 0 ≤ m) (v : Space N) :
    expval (((lossError N m)^2)^2) v ≤
      2*expval ((spinError N m)^2) v + (N:ℝ)^2/2*‖v‖^2 := by
  rw [hermitian_form_sq (self_square (lossError_symm _ _)),
    hermitian_form_sq (spinError_symm _ _),←resolution,←resolution (spinError N m v),
    ←resolution v,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : 2*l ≤ N
  · have he := loss_elementary (spin_nonneg hl)
      (show spin N l ≤ N/2 by rw [spin]; exact sub_le_self _ (Nat.cast_nonneg _))
      (show 0 ≤ N*m by positivity)
    rw [sq (lossError N m),mul_apply_eq_comp,loss_P,loss_P,spinError_P]
    simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,value]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg ‖P N l v‖)]
  simp [P_zero (not_le.mp hl)]

theorem loss_fourth_bound (d : Density ρ) (hm : 0 ≤ m) :
    mean ρ (((lossError N m)^2)^2) ≤
      2*mean ρ ((spinError N m)^2) + (N:ℝ)^2/2 := by
  rw [d.diagonal,d.diagonal]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (loss_fourth_form hm (d.basis i)) (d.p_nonneg i)
  simp only [d.basis.norm_eq_one,one_pow,mul_one,mul_add,mul_left_comm (d.p _) (2:ℝ),
    Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,d.sum_p,one_mul] at h
  exact h

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {σ : ∀ k, Op (n k)} {u v c : ℝ}

theorem loss_via_spin (hd : ∀ᶠ k in atTop, Density (σ k))
    (hn : Tendsto (fun k => (n k:ℝ)) atTop atTop) (hm : 0 ≤ m)
    (hs : Tendsto (fun k => mean (σ k) ((spinError (n k) m)^2)/(n k:ℝ)^4) atTop (𝓝 0)) :
    Tendsto (fun k => mean (σ k) (((lossError (n k) m)^2)^2)/(n k:ℝ)^4) atTop (𝓝 0) := by
  have ht := (hs.const_mul 2).add
    (((hn.const_div_atTop 1).pow 2).div_const 2)
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hd] with k d
    exact div_nonneg ((sq_nonneg _).trans (mean_variance d.positive d.trace
      (self_square (lossError_symm _ _)))) (by positivity)
  filter_upwards [hd,hn.eventually (eventually_gt_atTop 0)] with k d hn
  apply (div_le_div_of_nonneg_right (loss_fourth_bound d hm)
    (by positivity : 0 ≤ (n k:ℝ)^4)).trans_eq
  field_simp

theorem Optimal.loss_concentration (h : Optimal P σ u v m) (g : Diffuse P c)
    (hm : Phase u m) (hc : 0 < c) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) (((lossError (n k) m)^2)^2)/(n k:ℝ)^4) atTop (𝓝 0) :=
  loss_via_spin h.density g.sizes hm.bounds.1 (h.spin_concentration g hm hc hv hu)

theorem Optimal.loss_second (h : Optimal P σ u v m) (g : Diffuse P c)
    (hm : Phase u m) (hc : 0 < c) (hv : 0 ≤ v) (hu : v < u) :
    Tendsto (fun k => mean (σ k) ((lossError (n k) m)^2)/(n k:ℝ)^2) atTop (𝓝 0) := by
  have ht := (h.loss_concentration g hm hc hv hu).sqrt
  rw [Real.sqrt_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [h.density] with k d
    exact div_nonneg ((sq_nonneg _).trans (mean_variance d.positive d.trace
      (lossError_symm _ _))) (sq_nonneg _)
  filter_upwards [h.density] with k d
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,←pow_mul]
  exact div_le_div_of_nonneg_right (mean_variance d.positive d.trace
    (self_square (lossError_symm _ _))) (by positivity)

end Squeezing.GraphEnergy.MeanField
