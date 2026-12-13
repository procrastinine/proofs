module

public import Kpz.Profile.WaveAngleLogRate
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.GCongr

/-!
# The scale of the real multiplier

For widths s and t with s ≤ t ≤ s+1, the size of the parameter
is controlled by s and the two rapidities. The change in its square
has a further factor given by the distance between the two rows.
-/

@[expose] public section
noncomputable section

open Real

namespace Kpz.Profile.Cut.Increment


variable {s t a d u v : ℝ}

def weight (a s u : ℝ) := u^2 + ((s+a)/2)^2

lemma sizes (hs : 1 ≤ s) (ht : s ≤ t) (ht' : t ≤ s+1)
    (ha : 0 ≤ a) (had : a ≤ d) (u v : ℝ) :
    let U := s + |u| + |v|
    let L := d+2
    let δ := t-s + |u-v|
    weight a s u + weight a t v ≤ (2*L)^2*U^2 ∧
    (weight a s u - weight a t v)^2 ≤ (2*L)^2*U^2*δ^2 := by
  intro U L δ
  have hd : 0 ≤ d := ha.trans had
  have hL : 1 ≤ L := by unfold L; linarith
  have hs' : 0 < s := by linarith
  have hU : s ≤ U := by unfold U; linarith [abs_nonneg u,abs_nonneg v]
  have hu : U ≤ L*U := le_mul_of_one_le_left (hs'.le.trans hU) hL
  have h₁ : 0 ≤ (s+a)/2 := by positivity
  have h₂ : (s+a)/2 ≤ (t+a)/2 := by linarith
  have h₃ : (t+a)/2 ≤ L*U := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hU (zero_le_one.trans hL))
    unfold L
    nlinarith
  have hv : |u|+|v| ≤ L*U := by unfold U at hu ⊢; linarith
  have hx : u^2 ≤ (L*U)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg v]) _
  have hy : v^2 ≤ (L*U)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg u]) _
  constructor
  · unfold weight
    linarith [pow_le_pow_left₀ h₁ (h₂.trans h₃) 2,
      pow_le_pow_left₀ (h₁.trans h₂) h₃ 2]
  have h₄ : |u^2-v^2| ≤ 2*L*U*|u-v| := by
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (by linarith [abs_nonneg u,abs_nonneg v])) (abs_nonneg _)
  have h₅ : |((s+a)/2)^2-((t+a)/2)^2| ≤ 2*L*U*(t-s) := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by linarith : 0 ≤ (s+a)/2+(t+a)/2),
      abs_of_nonpos (sub_nonpos.mpr h₂)]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  rw [← mul_pow,← mul_pow,← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  rw [weight,weight,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add h₄ h₅).trans_eq ?_)
  unfold δ
  ring

lemma density_scale {B K x : ℝ} (hs : 1 ≤ s) (ht : s ≤ t) (ht' : t ≤ s+1)
    (ha : 0 ≤ a) (had : a ≤ d) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (he : x ≤ B * log (2*s) * (t-s+|u-v|)^2) :
    24*π*(weight a s u + weight a t v)*x + 72*π*K*(weight a s u - weight a t v)^2 ≤
      (24*π*B+144*π*K)*(2*(d+2))^2*(s+|u|+|v|)^2*log (2*s)*(t-s+|u-v|)^2 := by
  obtain ⟨h₁,h₂⟩ := sizes hs ht ht' ha had u v
  have h₃ : 1 ≤ 2*log (2*s) := by linarith [(Angle.log_scale hs).1]
  let y := (2*(d+2))^2*(s+|u|+|v|)^2
  have hy : 0 ≤ y := by unfold y; positivity
  calc
    _ ≤ 24*π*y*(B*log (2*s)*(t-s+|u-v|)^2) + 72*π*K*(y*(t-s+|u-v|)^2) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) he hx
        (by positivity)) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ ≤ 24*π*y*(B*log (2*s)*(t-s+|u-v|)^2) + 72*π*K*(y*(t-s+|u-v|)^2)*(2*log (2*s)) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) h₃)
    _ = _ := by unfold y; ring

end Kpz.Profile.Cut.Increment
