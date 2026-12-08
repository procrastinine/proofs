import Kpz.Transport.MomentumPropagator

/-! Uniform first and centered second Fourier differences of the finite dynamics. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Rows Kpz.Setting
set_option maxHeartbeats 1500000
variable {d : ℕ} [NeZero d]

private abbrev Op := Hs d →L[ℂ] Hs d
private abbrev A (b : ℤ) (L : ℕ) : Op (d:=d) := KΛ b L
private abbrev V (b : ℤ) (L : ℕ) (t : ℝ) : Op (d:=d) := UΛ b L t
private abbrev W (b : ℤ) (L : ℕ) (k t : ℝ) : Op (d:=d) := siteConj k (UΛ b L t)
private abbrev delta (b : ℤ) (L : ℕ) (k : ℝ) : Op (d:=d) :=
  Complex.I • (siteConj k (A b L)-A b L)
private def interpolation (b : ℤ) (L : ℕ) (k t s : ℝ) : Op (d:=d) :=
  W b L k s * V b L (t-s)

private lemma delta_norm (b : ℤ) (L : ℕ) (k : ℝ) : ‖delta (d:=d) b L k‖ ≤ 4*Dk k := by
  simpa [delta,norm_smul] using siteConj_generator_norm (d:=d) b L k

private lemma delta_pair (b : ℤ) (L : ℕ) (k : ℝ) :
    ‖delta (d:=d) b L k + delta b L (-k)‖ ≤ 4*Dk k^2 := by
  have h : delta (d:=d) b L k + delta b L (-k) = Complex.I • ((siteConj k (A b L)-A b L)+(siteConj (-k) (A b L)-A b L)) := by
    ext1 x; simp [delta,smul_add]
  rw [h,norm_smul,Complex.norm_I,one_mul]
  exact siteConj_generator_pair _ _ _

private lemma interpolation_deriv (b : ℤ) (L : ℕ) (k t s : ℝ) :
    HasDerivAt (interpolation (d:=d) b L k t)
      (W b L k s * delta b L k * V b L (t-s)) s := by
  have hw := siteConj_deriv k (finite_deriv_right (d:=d) b L s)
  rw [siteConj_mul,siteConj_smul] at hw
  have hv : HasDerivAt (fun u => V (d:=d) b L (t-u)) (-((Complex.I • A b L)*V b L (t-s))) s := by
    change HasDerivAt (UΛ (d:=d) b L ∘ fun u : ℝ => t-u) _ s
    convert (finite_deriv_left (d:=d) b L (t-s)).scomp s ((hasDerivAt_id s).const_sub t) using 1 <;> simp
  have E : W (d:=d) b L k s * delta b L k * V b L (t-s) =
      (W b L k s*(Complex.I • siteConj k (A b L)))*V b L (t-s) +
        W b L k s*(-((Complex.I • A b L)*V b L (t-s))) := by
    ext1 x
    simp [delta,smul_sub,sub_eq_add_neg,map_add,map_neg,smul_add]
  rw [E]; exact hw.mul hv

private lemma speed_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {B : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ∀ s, HasDerivAt f (f' s) s)
    (hb : ∀ s ∈ Icc 0 t, ‖f' s‖ ≤ B s) (hB : Continuous B) :
    ‖f t-f 0‖ ≤ ∫ s in (0:ℝ)..t, B s := by
  apply norm_sub_le_integral_of_norm_deriv_le_of_le ht
    (continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn
    (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
    (ae_of_all _ fun s hs => by rw [(hf s).deriv]; exact hb s ⟨hs.1.le,hs.2.le⟩)
    (hB.intervalIntegrable ..)

private lemma contraction_product {E : Type*} [NormedRing E] {V W : E}
    (hV : ‖V‖ ≤ 1) (hW : ‖W‖ ≤ 1) (B : E) : ‖V*B*W‖ ≤ ‖B‖ := by
  calc _ ≤ ‖V*B‖*‖W‖ := norm_mul_le .. 
    _ ≤ ‖V*B‖ := mul_le_of_le_one_right (norm_nonneg _) hW
    _ ≤ ‖V‖*‖B‖ := norm_mul_le .. 
    _ ≤ ‖B‖ := mul_le_of_le_one_left (norm_nonneg _) hV

lemma finite_conj_difference (b : ℤ) (L : ℕ) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖siteConj k (UΛ (d:=d) b L t) - UΛ b L t‖ ≤ 4*Dk k*t := by
  have h := speed_bound (B:=fun _ => 4*Dk k) ht (interpolation_deriv (d:=d) b L k t)
    (fun s _ => (contraction_product (finite_conj_norm b L k s) (finite_unit_norm b L (t-s)) _).trans
      (delta_norm b L k)) continuous_const
  simpa [interpolation,W,V,finite_zero_op,siteConj_one,mul_comm,mul_left_comm,mul_assoc] using h

private lemma pair_speed (b : ℤ) (L : ℕ) (k t s : ℝ) (hs : 0 ≤ s) :
    ‖W (d:=d) b L k s * delta b L k * V b L (t-s) +
      W b L (-k) s * delta b L (-k) * V b L (t-s)‖ ≤ 4*Dk k^2+32*Dk k^2*s := by
  let u : Op (d:=d) := V b L s
  let p : Op (d:=d) := W b L k s
  let m : Op (d:=d) := W b L (-k) s
  let a : Op (d:=d) := delta b L k
  let c : Op (d:=d) := delta b L (-k)
  let v : Op (d:=d) := V b L (t-s)
  change ‖p*a*v+m*c*v‖ ≤ _
  have he : p*a*v+m*c*v = ((p-u)*a+(m-u)*c + u*(a+c))*v := by
    ext1 x
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,map_add]
    abel
  have hk : Dk (-k) = Dk k := by simp [Dk,neg_div]
  have hp : ‖p-u‖ ≤ 4*Dk k*s := finite_conj_difference b L k hs
  have hm : ‖m-u‖ ≤ 4*Dk k*s := by simpa only [hk] using finite_conj_difference (d:=d) b L (-k) hs
  have ha : ‖a‖ ≤ 4*Dk k := delta_norm b L k
  have hc : ‖c‖ ≤ 4*Dk k := by simpa only [hk] using delta_norm (d:=d) b L (-k)
  have h₁ := (norm_mul_le (p-u) a).trans (mul_le_mul hp ha (norm_nonneg _) (by positivity [Dk_nonneg k]))
  have h₂ := (norm_mul_le (m-u) c).trans (mul_le_mul hm hc (norm_nonneg _) (by positivity [Dk_nonneg k]))
  have h₃ : ‖u*(a+c)‖ ≤ 4*Dk k^2 :=
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (finite_unit_norm b L s)).trans (delta_pair b L k))
  rw [he]
  apply (norm_mul_le ..).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (finite_unit_norm b L (t-s))).trans
  calc _ ≤ (‖(p-u)*a‖+‖(m-u)*c‖)+‖u*(a+c)‖ :=
          (norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)
    _ ≤ _ := by linarith only [h₁,h₂,h₃]

theorem finite_conj_centered (b : ℤ) (L : ℕ) (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(siteConj k (UΛ (d:=d) b L t) - UΛ b L t) + (siteConj (-k) (UΛ b L t)- UΛ b L t)‖
      ≤ 4*Dk k^2*t+16*Dk k^2*t^2 := by
  let F := fun s => interpolation (d:=d) b L k t s + interpolation b L (-k) t s
  have h := speed_bound (f:=F) (B:=fun s => 4*Dk k^2+32*Dk k^2*s) ht
    (fun s => (interpolation_deriv b L k t s).add (interpolation_deriv b L (-k) t s))
    (fun s hs => pair_speed b L k t s hs.1) (by fun_prop)
  have E : ∫ s in (0:ℝ)..t, (4*Dk k^2+32*Dk k^2*s) = 4*Dk k^2*t+16*Dk k^2*t^2 := by
    have h₁ : Continuous (fun _ : ℝ => 4*Dk k^2) := continuous_const
    have h₂ : Continuous (fun s : ℝ => 32*Dk k^2*s) := by fun_prop
    rw [intervalIntegral.integral_add (h₁.intervalIntegrable ..)
      (h₂.intervalIntegrable ..),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,integral_id]
    simp; ring
  rw [E] at h
  simpa only [F,interpolation,W,V,sub_self,sub_zero,finite_zero_op,siteConj_one,mul_one,one_mul,
    add_sub_add_comm] using h

end Kpz.Transport

