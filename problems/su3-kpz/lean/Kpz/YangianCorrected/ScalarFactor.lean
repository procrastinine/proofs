import Kpz.YangianCorrected.Jets
import Kpz.YangianCorrected.Schedule

/-!
# Numerical factors of analytic matrices

Two analytic matrices may agree, to a high order at zero, up to a factor that
is a power series with numerical coefficients. If one of them is invertible,
then the factor is also an analytic function, and the matrices agree with this
factor on the whole disc.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Asymptotics Topology Filter Finset Metric

/-- A power series with numerical coefficients. -/
def numbers (A : Type*) [Ring A] [Algebra ℂ A] (c : ℕ → ℂ) : PowerSeries A :=
  PowerSeries.mk fun n => c n•1

namespace Jet
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A]

/-- The value of a truncated series of numbers. -/
def partialSum (c : ℕ → ℂ) (m : ℕ) (z : ℂ) : ℂ := ∑ n ∈ range (m+1), z^n*c n

theorem jet_partialSum (c : ℕ → ℂ) (m : ℕ) :
    Jet m (fun z => partialSum c m z•(1:A)) (numbers A c) := by
  have h : (fun z => partialSum c m z•(1:A)) = jetSum m (numbers A c) := by
    funext z
    simp only [partialSum,jetSum,Doublet.trunc,numbers,PowerSeries.coeff_mk,Finset.sum_smul,smul_smul]
  rw [h]
  refine ⟨(jetSum_continuous m _).continuousAt,?_⟩
  simp only [sub_self]
  exact isLittleO_zero _ _

variable {T G H : ℂ → A} {P : PowerSeries A} {c : ℕ → ℂ} {p s : ℕ} {K L N : ℝ}

/-- The factor between two analytic matrices whose series differ by numbers. -/
theorem scalar_factor (hs : 0 < s) (hT : DifferentiableOn ℂ T (ball 0 1)) (hH : DifferentiableOn ℂ H (ball 0 1))
    (bT : ∀ z : ℂ, ‖z‖ < 1 → ‖T z‖ ≤ K) (bH : ∀ z : ℂ, ‖z‖ < 1 → ‖H z‖ ≤ L)
    (bG : ∀ z : ℂ, ‖z‖ < 1 → ‖G z‖ ≤ N) (h₁ : ∀ z : ℂ, ‖z‖ < 1 → H z*G z = 1)
    (h₂ : ∀ z : ℂ, ‖z‖ < 1 → G z*H z = 1) (jT : Jet (Doublet.order p s) T (P*numbers A c))
    (jG : Jet (Doublet.order p s) G P) (hT₀ : T 0 = 1) (hG₀ : G 0 = 1)
    (ℓ : A →L[ℂ] ℂ) (hℓ : ‖ℓ‖ ≤ 1) (hℓ₁ : ℓ 1 = 1) :
    ℓ (H 0*T 0) = 1 ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖T z-ℓ (H z*T z)•G z‖ ≤ N*(2*(L*K))/(s:ℝ)^p := by
  have hz₀ : ‖(0:ℂ)‖ < 1 := by simp
  have hH₀ : H 0 = 1 := by simpa [hG₀] using h₁ 0 hz₀
  refine ⟨by rw [hH₀,hT₀,one_mul,hℓ₁],fun z hz => ?_⟩
  let E : ℂ → A := fun z => H z*T z-ℓ (H z*T z)•1
  have hHT : DifferentiableOn ℂ (fun z => H z*T z) (ball 0 1) := hH.mul hT
  have hE : DifferentiableOn ℂ E (ball 0 1) :=
    hHT.sub ((ℓ.differentiable.comp_differentiableOn hHT).smul_const 1)
  have hK : 0 ≤ K := (norm_nonneg _).trans (bT 0 hz₀)
  have hL : 0 ≤ L := (norm_nonneg _).trans (bH 0 hz₀)
  have hN : 0 ≤ N := (norm_nonneg _).trans (bG 0 hz₀)
  have hℓb (x : A) : ‖ℓ x•(1:A)‖ ≤ ‖x‖ := by
    rw [norm_smul,norm_one,mul_one]
    simpa using ℓ.le_of_opNorm_le hℓ x
  have bE (z : ℂ) (hz : ‖z‖ < 1) : ‖E z‖ ≤ 2*(L*K) := by
    have hp : ‖H z*T z‖ ≤ L*K :=
      (norm_mul_le _ _).trans (mul_le_mul (bH z hz) (bT z hz) (norm_nonneg _) hL)
    have := (norm_sub_le (H z*T z) (ℓ (H z*T z)•1)).trans (add_le_add hp ((hℓb _).trans hp))
    linarith
  have hE₀ : E 0 = 0 := by
    simp only [E,hH₀,hT₀,one_mul,hℓ₁,one_smul,sub_self]
  let C : ℂ → ℂ := partialSum c (Doublet.order p s)
  have hd : (fun z => T z-G z*(C z•1)) =o[𝓝 0] (fun z : ℂ => ‖z‖^Doublet.order p s) :=
    jT.cancel (jG.mul (jet_partialSum c _))
  have hd' : (fun z => H z*T z-C z•1) =o[𝓝 0] (fun z : ℂ => ‖z‖^Doublet.order p s) := by
    refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨L,?_⟩) hd
    filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
    rw [mem_ball,dist_zero_right] at hz
    have h : H z*T z-C z•1 = H z*(T z-G z*(C z•1)) := by
      rw [mul_sub,← mul_assoc,h₁ z hz,one_mul]
    rw [h]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bH z hz) (norm_nonneg _))
  have hE' : E =o[𝓝 0] (fun z : ℂ => ‖z‖^Doublet.order p s) := by
    refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨2,Eventually.of_forall fun z => ?_⟩) hd'
    have h : E z = (H z*T z-C z•1)-ℓ (H z*T z-C z•1)•1 := by
      rw [map_sub,map_smul,hℓ₁,smul_eq_mul,mul_one,sub_smul]
      simp only [E]
      abel
    rw [h,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hℓb _))
  have hh := Doublet.small_defect one_pos (by positivity) hs hE hE₀ bE hE' hz
  have hz' : ‖z‖ < 1 := by linarith
  have h : T z-ℓ (H z*T z)•G z = G z*E z := by
    simp only [E]
    rw [mul_sub,← mul_assoc,h₂ z hz',one_mul,mul_smul_comm,mul_one]
  rw [h,mul_div_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul (bG z hz') hh (norm_nonneg _) hN)

end Jet
end Kpz.Yangian.Corrected
