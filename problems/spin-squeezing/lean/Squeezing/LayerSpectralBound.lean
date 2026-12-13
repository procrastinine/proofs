module

public import Squeezing.LayerAmplitude
public import Squeezing.LayerTransition

@[expose] public section

/-!
# Spectral power and bare stiffness

The measured transition preserves the hidden word. The change of the
angular velocity between the incoming and outgoing transitions is
therefore the bare quadratic coefficient times the charge spacing.
All bounds below allow a varying positive inverse temperature.
-/

noncomputable section
namespace Squeezing.Layer.Thermal.Form

open RotationSpectrum

variable {n : ℕ} {κ β α J m r c C : ℝ}
variable (F : Form)

theorem directed_eq (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r)
    (f : ℝ → ℝ) : directed (F.data hn J κ m hα hr) f =
      F.avg n J κ α (fun i => outgoing m i * f (F.forward α r i)) := by
  rw [directed_sum _ (v:=F.forward α r) (fun i j h => (F.gap hn hα hr i j h).1)]
  apply Finset.sum_congr rfl
  intro i _
  erw [F.row hn J κ m hα hr i]
  rfl

theorem backward_eq (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r)
    (f : ℝ → ℝ) : backward (F.data hn J κ m hα hr) f =
      F.avg n J κ α (fun i => incoming m i * f (F.reverse α r i)) := by
  rw [backward_sum _ (v:=F.reverse α r) (fun i j h => (F.gap hn hα hr i j h).2)]
  apply Finset.sum_congr rfl
  intro i _
  erw [F.col hn J κ m hα hr i]
  rfl

def gapBound (m r c C : ℝ) := 2*ceiling m*F.cap c C (F.speed C r)

theorem gapBound_pos (hm : 0 < m) (r : ℝ) (hc : 0 < c) (hC : 0 < C) :
    0 < F.gapBound m r c C := by
  have := F.cap_pos hc hC (F.speed C r)
  have := ceiling_pos hm
  unfold gapBound
  positivity

theorem spectral_moment (hn : 0 < n) (J κ : ℝ) (hm : 0 < m)
    (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C) (hr : 0 < r) (k : ℕ) (hk : k ≤ 4) :
    symmetricMoment (F.data hn J κ m (hc.trans_le hl) hr) k ≤ F.gapBound m r c C := by
  rw [symmetric_eq,directed_eq,backward_eq,gapBound,mul_assoc,two_mul]
  have h := (ceiling_pos hm).le
  apply add_le_add
  · apply le_trans _ (mul_le_mul_of_nonneg_left (F.avg_bound hn J κ hc hl hu
      (F.speed_nonneg C r) (fun i => (F.speed_bound hn (hc.trans_le hl) hu hr i).1) k hk) h)
    rw [←avg_mul]
    exact F.avg_mono _ _ _ fun i => mul_le_mul_of_nonneg_right
      (intensity_bounds hn hm i).2.1 (by positivity)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (F.avg_bound hn J κ hc hl hu
      (F.speed_nonneg C r) (fun i => (F.speed_bound hn (hc.trans_le hl) hu hr i).2) k hk) h)
    rw [←avg_mul]
    exact F.avg_mono _ _ _ fun i => mul_le_mul_of_nonneg_right
      (intensity_bounds hn hm i).2.2.2 (by positivity)

theorem commutator (hn : 0 < n) (J κ : ℝ) (hm : 0 < m) (hα : 0 < α) (hr : 0 < r) :
    0 ≤ (F.data hn J κ m hα hr).asymmetry / step n ∧
    (F.data hn J κ m hα hr).asymmetry / step n ≤ step n/m^2 := by
  have hs := step_pos hn
  have he : (F.data hn J κ m hα hr).asymmetry =
      F.avg n J κ α (fun i => |outgoing m i-incoming m i|) := by
    apply Finset.sum_congr rfl
    intro i _
    erw [F.row hn J κ m hα hr i,F.col hn J κ m hα hr i]
    rfl
  rw [he]
  constructor
  · exact div_nonneg (F.avg_nonneg _ _ _ (fun i => abs_nonneg _)) hs.le
  · rw [div_le_iff₀ hs]
    apply (F.avg_mono _ _ _ (asymmetry_bound hn hm)).trans_eq
    rw [avg_const]
    ring

theorem defect_data (hn : 0 < n) (J κ m : ℝ) (hα : 0 < α) (hr : 0 < r) :
    (F.data hn J κ m hα hr).defect = F.defect n J κ m α := by
  apply Finset.sum_congr rfl
  intro i _
  erw [F.row hn J κ m hα hr i]
  rfl

theorem signed_error (hn : 0 < n) (J κ : ℝ) (hm : 0 < m)
    (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C) (hr : 0 < r) :
    |signed (F.data hn J κ m (hc.trans_le hl) hr) / step n - α/r*F.a| ≤
      step n/m^2 * F.cap c C (F.speed C r) + α/r*F.a*F.defect n J κ m α := by
  have hs := step_pos hn
  have ha := hc.trans_le hl
  have h := F.ha
  have he (i : Joint n) :
      |(outgoing m i * F.forward α r i - incoming m i * F.reverse α r i) / step n -
        α/r*F.a| ≤ step n/m^2 * |F.reverse α r i| + α/r*F.a*|outgoing m i-1| := by
    rw [show (outgoing m i * F.forward α r i - incoming m i * F.reverse α r i) / step n -
        α/r*F.a = (outgoing m i - incoming m i)/step n * F.reverse α r i +
        α/r*F.a*(outgoing m i-1) by rw [forward,reverse]; field_simp; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_div,abs_of_pos hs,
      abs_of_pos (show 0 < α/r*F.a by positivity)]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [div_le_iff₀ hs,div_mul_eq_mul_div,←pow_two]
    exact asymmetry_bound hn hm i
  rw [signed,directed_eq,backward_eq]
  simp only [id_eq]
  conv_lhs =>
    rw [←avg_sub,←avg_div,←F.avg_const n J κ α (α/r*F.a),←avg_sub]
  apply (F.abs_avg _ _ _ _).trans
  apply (F.avg_mono _ _ _ he).trans
  rw [avg_add,avg_mul,avg_mul]
  have hb := F.avg_bound hn J κ hc hl hu (F.speed_nonneg C r)
    (fun i => (F.speed_bound hn ha hu hr i).2) 1 (by decide)
  simp only [pow_one] at hb
  exact add_le_add_left (mul_le_mul_of_nonneg_left hb (by positivity)) _

def spectralError (n : ℕ) (J κ m r c C α u : ℝ) :=
  ((u/2)^2*r + r^2*step n)*F.gapBound m r c C +
    (step n/m^2 * F.cap c C (F.speed C r) + α/r*F.a*F.defect n J κ m α)

theorem power_bound (hn : 0 < n) (J κ : ℝ) (hm : 0 < m)
    (hc : 0 < c) (hl : c ≤ α) (hu : α ≤ C) (hr : 0 < r) (u : ℝ) :
    |(F.data hn J κ m (hc.trans_le hl) hr).law.power u - α/r*F.a| ≤
      F.spectralError n J κ m r c C α u := by
  let g := F.data hn J κ m (hc.trans_le hl) hr
  have h := step_pos hn
  have h₁ := (power_loss g u).trans (mul_le_mul_of_nonneg_left
    (F.spectral_moment hn J κ hm hc hl hu hr 4 (by decide)) (by positivity))
  have h₂ := (sum_rule g).trans (mul_le_mul_of_nonneg_left
    (F.spectral_moment hn J κ hm hc hl hu hr 3 (by decide)) (by positivity))
  have h₃ := F.signed_error hn J κ hm hc hl hu hr
  rw [spectralError,add_mul]
  exact (abs_sub_le _ (signed g / step n) _).trans (add_le_add
    ((abs_sub_le _ g.law.total _).trans (add_le_add h₁ h₂)) h₃)

end Squeezing.Layer.Thermal.Form
