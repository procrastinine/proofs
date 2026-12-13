module

public import Squeezing.GraphEnergyClipped

@[expose] public section

/-!
# Fourier sums and the charge structure factor

The transform is unnormalized. Dividing its squared norm by the number
of sites gives the intensity at a single frequency.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]


def transform (z : Γ → ℝ) (k : Mode Γ) : ℂ := ∑ i, k i * (z i:ℂ)

def synthesize (u : Mode Γ → ℂ) (x : Γ) : ℂ :=
  (∑ k, conj (k x) * u k) / (volume Γ:ℂ)

def intensity (z : Γ → ℝ) (k : Mode Γ) : ℝ := ‖transform z k‖^2/volume Γ

theorem intensity_nonneg (z : Γ → ℝ) (k : Mode Γ) : 0 ≤ intensity z k :=
  div_nonneg (sq_nonneg _) (vol_pos Γ).le

theorem orthogonal (i j : Γ) [DecidableEq Γ] :
    ∑ k : Mode Γ, k i * conj (k j) = if i = j then (volume Γ:ℂ) else 0 := by
  have he (k : Mode Γ) : k i * conj (k j) = k (i-j) := by
    rw [sub_eq_add_neg,k.map_add_eq_mul,k.map_neg_eq_conj]
  simp only [he,AddChar.sum_apply_eq_ite,sub_eq_zero,volume_complex]

theorem orthogonal_dual (k l : Mode Γ) [DecidableEq (Mode Γ)] :
    ∑ i, k i * conj (l i) = if k = l then (volume Γ:ℂ) else 0 := by
  have he (i : Γ) : k i * conj (l i) = (k-l) i := by
    rw [AddChar.sub_apply,l.map_neg_eq_conj]
  simp only [he,AddChar.sum_eq_ite,sub_eq_zero,volume_complex]

theorem synthesize_pair (u : Mode Γ → ℂ) (k : Mode Γ) :
    ∑ i, k i * synthesize u i = u k := by
  classical
  have hv : (volume Γ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vol_pos Γ).ne'
  simp only [synthesize,←mul_div_assoc,←sum_div,Finset.mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←Finset.sum_mul,orthogonal_dual,ite_mul,zero_mul,sum_ite_eq,mem_univ,
    ite_true,mul_div_cancel_left₀ _ hv]

theorem transform_pair (z : Γ → ℝ) (u : Mode Γ → ℂ) :
    ∑ i, (z i:ℂ) * synthesize u i = (∑ k, conj (transform z k)*u k)/(volume Γ:ℂ) := by
  simp only [synthesize,←mul_div_assoc,←sum_div,Finset.mul_sum,transform,map_sum,
    map_mul,Complex.conj_ofReal,Finset.sum_mul]
  rw [sum_comm]
  exact congrArg (fun x : ℂ => x/(volume Γ:ℂ)) (sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring)

theorem synthesis_energy (u : Mode Γ → ℂ) :
    ∑ i, ‖synthesize u i‖^2 = (∑ k, ‖u k‖^2)/volume Γ := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_div,Complex.sq_norm,←Complex.mul_conj]
  have he (i : Γ) : synthesize u i * conj (synthesize u i) =
      (∑ k, k i * synthesize u i * conj (u k))/(volume Γ:ℂ) := by
    conv_lhs => rhs; rw [synthesize,map_div₀,map_sum,Complex.conj_ofReal]
    simp only [map_mul,starRingEnd_self_apply,←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  simp only [he,←sum_div]
  rw [sum_comm]
  simp only [←Finset.sum_mul,synthesize_pair]

theorem inversion (z : Γ → ℝ) (i : Γ) : synthesize (transform z) i = z i := by
  classical
  have hv : (volume Γ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (vol_pos Γ).ne'
  simp only [synthesize,transform,Finset.mul_sum,←mul_assoc]
  rw [sum_comm]
  simp only [←Finset.sum_mul,mul_comm (conj (_:ℂ)),orthogonal,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,mul_div_cancel_left₀ _ hv]

theorem parseval (z : Γ → ℝ) : ∑ k, intensity z k = ∑ i, (z i)^2 := by
  have he := synthesis_energy (transform z)
  simp only [inversion,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  simpa only [intensity,←sum_div] using he.symm



omit [Fintype Γ] in
def diff (e : Γ) (z : Γ → ℝ) (i : Γ) := z i-z (i+e)

theorem diff_transform (e : Γ) (z : Γ → ℝ) (k : Mode Γ) :
    transform (diff e z) k = (1-conj (k e))*transform z k := by
  have he : ∑ i, k i * (z (i+e):ℂ) = conj (k e) * transform z k := by
    rw [transform,Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight e) _ _ fun i => ?_
    change _ = conj (k e) * (k (i+e) * (z (i+e):ℂ))
    rw [←mul_assoc,←k.map_neg_eq_conj,←k.map_add_eq_mul,show -e+(i+e)=i by abel]
  rw [transform]
  simp only [diff,Complex.ofReal_sub,mul_sub,sum_sub_distrib]
  rw [he,sub_mul,one_mul]
  rfl

theorem difference_intensity (e : Γ) (z : Γ → ℝ) (k : Mode Γ) :
    intensity (diff e z) k = 2*step e k*intensity z k := by
  rw [intensity,intensity,diff_transform,norm_mul,mul_pow,←map_one (conj : ℂ →+* ℂ),
    ←map_sub,Complex.norm_conj,step_sq,mul_div_assoc]

theorem mean_difference (e : Γ) (z : Γ → ℝ) :
    ∑ i, (diff e z i)^2 = 2*∑ k, step e k * intensity z k := by
  simp only [←parseval,difference_intensity,Finset.mul_sum,mul_assoc]

end Squeezing.GraphEnergy.Clipped
