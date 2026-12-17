import Kpz.ThermalPressure.JointPacket
import Kpz.ThermalPressure.JointNorm

/-!
# A spectral arc bound for arbitrary local approximants
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

open Kpz.Setting
variable {A : Model E R ρ} {D : Transform ρ e}
  {δ σ C B k : ℝ} {s : Set X} {N : ℕ}

lemma coeff_norm (D : Transform ρ e) (x : H) : ‖coeff D x‖ ≤ ‖x‖ := by
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed ρ e).completeSpace_coe
  change ‖D.transform (project ρ e x)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact (cyclicSpace ρ e).norm_orthogonalProjectionOnto_apply_le x

lemma coeff_integrable (D : Transform ρ e) (x : H) :
    Integrable (fun y => ‖coeff D x y‖^2) (cyclicLaw ρ e) :=
  (memLp_two_iff_integrable_sq_norm
    (Lp.memLp (coeff D x)).aestronglyMeasurable).mp (Lp.memLp _)

theorem Model.packet_mass (A : Model E R ρ) (D : Transform ρ e) (x : H)
    (hd : 0 < δ) (hs : MeasurableSet s)
    (hc : ∀ y ∈ s, ‖1-ph k 1*A.space 1 y‖ ≤ δ) :
    ∫ y in s, ‖coeff D x y‖^2 ∂cyclicLaw ρ e ≤
      8 * δ * ‖E.packet k ⌈(2*δ)⁻¹⌉₊ x‖^2 := by
  let n := ⌈(2*δ)⁻¹⌉₊
  let v := ρ (waves A k n) x
  let μ := cyclicLaw ρ e
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil (2*δ)⁻¹)
  have hi : ((n:ℝ)/2)^2 * (∫ y in s, ‖coeff D x y‖^2 ∂μ) ≤ ‖v‖^2 := by
    rw [← integral_const_mul]
    refine le_trans ?_ (le_trans (integral_mono_measure (Measure.restrict_le_self (s:=s))
      (ae_of_all _ fun _ => sq_nonneg _) (coeff_integrable D v)) ?_)
    · apply integral_mono_ae (((coeff_integrable D x).const_mul _).restrict)
        (coeff_integrable D v).restrict
      filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (coeff_mul D x (waves A k n))]
        with y hy hv
      change _ ≤ ‖coeff D (ρ (waves A k n) x) y‖^2
      rw [hv,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (waves_lower hd (hc y hy)) _) (sq_nonneg _)
    rw [square_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) (coeff_norm D v) _
  have he : ‖v‖^2 = (n:ℝ)*‖E.packet k n x‖^2 := by
    unfold v
    rw [← waves_op,smul_apply,norm_smul,mul_pow,Complex.norm_real,
      Real.norm_of_nonneg (sqrt_nonneg _),Real.sq_sqrt hn.le]
  have hl : 1 ≤ 2*δ*n := (inv_le_iff_one_le_mul₀' (by positivity : 0 < 2*δ)).mp
    (Nat.le_ceil (2*δ)⁻¹)
  rw [he] at hi
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n:ℝ)/2)^2)
  refine hi.trans ?_
  calc
    _ ≤ (2*δ*n) * ((n:ℝ)*‖E.packet k n x‖^2) :=
      le_mul_of_one_le_left (by positivity) hl
    _ = _ := by unfold n; ring

end Joint

end Kpz.ThermalPressure
