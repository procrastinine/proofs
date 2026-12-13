module

public import Squeezing.LayerVelocityMoments
public import Squeezing.LayerConcentrated

@[expose] public section

/-!
# Thermal normalization of the measured raising operator

Near the ordered radius the two strengths of the raising operator agree
to leading order. The axial charge contributes only at order 1/N in
thermal mean. The difference of the strengths has a uniform bound of
this order even without averaging.
-/

noncomputable section
namespace Squeezing.Layer.Thermal

open Filter RotationSpectrum
open scoped Topology

variable {n : ℕ} {κ β α J m r c C : ℝ} {A : ℕ → ℝ}

def outgoing (m : ℝ) (i : Joint n) := intensity i.1/(m*volume n)^2

def incoming (m : ℝ) (i : Joint n) := (intensity i.1+2*axial i.1)/(m*volume n)^2

def ceiling (m : ℝ) := 2/m^2

theorem ceiling_pos (hm : 0 < m) : 0 < ceiling m := by unfold ceiling; positivity

theorem intensity_bounds (hn : 0 < n) (hm : 0 < m) (i : Joint n) :
    0 ≤ outgoing m i ∧ outgoing m i ≤ ceiling m ∧
    0 ≤ incoming m i ∧ incoming m i ≤ ceiling m := by
  have h := volume_pos hn
  obtain ⟨j,hj,he⟩ := top i.1
  have hv := (density_bound hn (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).2
  rw [density,←he,div_le_iff₀ (by positivity)] at hv
  have ht : |axial i.1| ≤ volume n := by
    rw [volume]
    linarith [axial_bound i.1,abs_nonneg (axial i.1)]
  have hv' := volume_one hn
  have hs := radial_eq i.1
  have hl := radial_ge i.1
  rw [abs_le] at ht
  unfold outgoing incoming ceiling
  refine ⟨div_nonneg ((levels n).d.row_nonneg _) (sq_nonneg _),?_,
    div_nonneg ((levels n).d.col_nonneg _) (sq_nonneg _),?_⟩
  all_goals
    field_simp
    nlinarith [le_abs_self (axial i.1),neg_le_abs (axial i.1)]

theorem asymmetry_bound (hn : 0 < n) (hm : 0 < m) (i : Joint n) :
    |outgoing m i-incoming m i| ≤ step n^2/m^2 := by
  have h := volume_pos hn
  rw [outgoing,incoming,←sub_div,sub_add_cancel_left,abs_div,abs_neg,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sq_nonneg (m*volume n)),step_sq]
  field_simp
  unfold volume
  linarith only [axial_bound i.1]

theorem amplitude_bound (hn : 0 < n) (hm : 0 < m) (i : Joint n) :
    |outgoing m i-1| ≤
      (|casimirDensity i.1-m^2| + (1+|q i.1|^2)/volume n)/m^2 := by
  have h := volume_pos hn
  have he : outgoing m i-1 =
      ((casimirDensity i.1-m^2) - axial i.1/volume n^2 - q i.1^2/volume n)/m^2 := by
    rw [outgoing,casimirDensity,radial_eq,q,mul_pow (step n),step_sq]
    field_simp
    ring
  have ht : |axial i.1|/volume n^2 ≤ 1/volume n := by
    field_simp
    rw [volume]
    linarith [axial_bound i.1,abs_nonneg (axial i.1)]
  rw [he,abs_div,abs_of_nonneg (sq_nonneg m),sq_abs]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ q i.1^2/volume n)]
  apply (add_le_add_left (abs_sub _ _) _).trans
  rw [abs_div,abs_of_nonneg (sq_nonneg (volume n))]
  linarith only [ht,add_div (1:ℝ) (q i.1^2) (volume n)]

namespace Form

variable (F : Form)

theorem avg_nonneg (J κ α : ℝ) {f : Joint n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ F.avg n J κ α f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (F.probability_pos _ _ _ _ _).le (hf i)

theorem avg_mono (J κ α : ℝ) {f g : Joint n → ℝ} (hf : ∀ i, f i ≤ g i) :
    F.avg n J κ α f ≤ F.avg n J κ α g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (F.probability_pos _ _ _ _ _).le

theorem avg_const (n : ℕ) (J κ α a : ℝ) : F.avg n J κ α (fun _ => a) = a := by
  rw [avg,←Finset.sum_mul,F.probability_sum,one_mul]

theorem avg_add (J κ α : ℝ) (f g : Joint n → ℝ) :
    F.avg n J κ α (fun i => f i+g i) = F.avg n J κ α f + F.avg n J κ α g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

theorem avg_sub (J κ α : ℝ) (f g : Joint n → ℝ) :
    F.avg n J κ α (fun i => f i-g i) = F.avg n J κ α f - F.avg n J κ α g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_mul (J κ α a : ℝ) (f : Joint n → ℝ) :
    F.avg n J κ α (fun i => a*f i) = a*F.avg n J κ α f := by
  simp only [avg,Finset.mul_sum,mul_left_comm a]

theorem avg_div (J κ α : ℝ) (f : Joint n → ℝ) (a : ℝ) :
    F.avg n J κ α (fun i => f i/a) = F.avg n J κ α f/a := by
  simp only [avg,mul_div_assoc',Finset.sum_div]

theorem abs_avg (J κ α : ℝ) (f : Joint n → ℝ) :
    |F.avg n J κ α f| ≤ F.avg n J κ α (fun i => |f i|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum fun i _ => by rw [abs_mul,abs_of_pos (F.probability_pos _ _ _ _ _)]

theorem radial_concentration (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => F.avg n J κ (A n) (fun i => |casimirDensity i.1-m^2|))
      atTop (𝓝 0) := by
  have h := concentrated ho (hA.mul_const J) (Real.exp_pos (-(2*β*F.d))) zero_lt_one
    (f:=fun n => F.w n κ (A n)) (by
      filter_upwards [volume_large,temperature_band hβ hA] with n hn ht
      have ha : 0 ≤ A n := (half_pos hβ).le.trans ht.1
      exact comparable_weight _ _ (F.w_pos n κ (A n))
        (by simpa using F.w_lower hn κ ha ht.2 0) zero_lt_one (fun k _ => F.w_one _ _ ha _))
  apply h.congr'
  filter_upwards with n
  rw [avg,F.sum_measured_test J κ (A n) (fun i => |casimirDensity i-m^2|)]
  simp only [integral,measured,denominator,div_mul_eq_mul_div,Finset.sum_div]

def defect (n : ℕ) (J κ m α : ℝ) :=
  F.avg n J κ α (fun i => |outgoing m i-1|)

theorem defect_nonneg (n : ℕ) (J κ m α : ℝ) : 0 ≤ F.defect n J κ m α :=
  F.avg_nonneg _ _ _ fun _ => abs_nonneg _

theorem defect_limit (ho : Ordered (β*J) m) (κ : ℝ) (hβ : 0 < β)
    (hA : Tendsto A atTop (𝓝 β)) :
    Tendsto (fun n => F.defect n J κ m (A n)) atTop (𝓝 0) := by
  let K := F.cap (β/2) (2*β) (1/F.lower)
  have h := ((F.radial_concentration ho κ hβ hA).add (inv_volume.const_mul (1+K))).div_const (m^2)
  rw [mul_zero,add_zero,zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n => F.defect_nonneg _ _ _ _ _
  filter_upwards [volume_large,temperature_band hβ hA] with n hn ht
  apply (F.avg_mono J κ (A n) (amplitude_bound hn ho.radius)).trans
  rw [avg_div,avg_add,avg_div,avg_add,avg_const,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (add_le_add_right (div_le_div_of_nonneg_right
    (add_le_add_right (F.charge_bound hn J κ (half_pos hβ) ht.1 ht.2 2 (by decide)) _)
      (volume_pos hn).le) _) (sq_nonneg _)

end Form
end Squeezing.Layer.Thermal
