import Kpz.ThermalPressure.JointAbel
import Kpz.ThermalCurrent.MarkedSeries
import Kpz.ThermalTransport.PacketNorm

/-!
# Resolution of a momentum interval by a single finite wave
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

def waves (A : Model E R ρ) (k : ℝ) (N : ℕ) : C(X,ℂ) :=
  ∑ j ∈ Finset.range N, ph k j • A.space j

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma Model.space_nat (A : Model E R ρ) (j : ℕ) :
    A.space j = (A.space 1)^j := by
  induction j with
  | zero =>
    apply A.faithful
    rw [Nat.cast_zero,A.shift,pow_zero,map_one]
    exact ContinuousLinearMap.ext E.zero
  | succ j ih =>
    rw [pow_succ,← ih,Nat.cast_succ]
    apply A.faithful
    rw [map_mul,A.shift,A.shift,A.shift]
    exact (ContinuousLinearMap.ext (E.add _ _)).symm

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma waves_apply (A : Model E R ρ) (k : ℝ) (N : ℕ) (x : X) :
    waves A k N x = ∑ j ∈ Finset.range N, (ph k 1 * A.space 1 x)^j := by
  simp only [waves, ContinuousMap.sum_apply, ContinuousMap.smul_apply,A.space_nat,
    smul_eq_mul,Kpz.ThermalCurrent.ph_nat,ContinuousMap.pow_apply,mul_pow]

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma waves_op (A : Model E R ρ) (k : ℝ) (N : ℕ) :
    (Real.sqrt N : ℂ) • E.packet k N = ρ (waves A k N) := by
  rw [waves,map_sum]
  simp_rw [map_smul,A.shift]
  by_cases h : N = 0
  · simp [h]
  rw [Equilibrium.packet,smul_smul,Complex.ofReal_inv,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (by exact_mod_cast Nat.pos_of_ne_zero h))),one_smul]

lemma powers_lower {z : ℂ} (h : ‖z‖ = 1) (hd : ‖1-z‖ ≤ δ)
    (hm : ∀ j : ℕ, j < N → j * δ ≤ 1/2) :
    (N:ℝ)/2 ≤ ‖∑ j ∈ Finset.range N, z^j‖ := by
  have he (j : ℕ) : ‖1-z^j‖ ≤ j*δ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,show 1 - z^j*z = (1-z^j)+z^j*(1-z) by ring]
      apply (norm_add_le _ _).trans
      rw [norm_mul,norm_pow,h,one_pow,one_mul,Nat.cast_succ]
      linarith
  have hb : ‖(N:ℂ) - ∑ j ∈ Finset.range N, z^j‖ ≤ N/2 := by
    rw [show (N:ℂ) = ∑ _j ∈ Finset.range N, (1:ℂ) by simp,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1/2:ℝ))
      (fun j hj => (he j).trans (hm j (Finset.mem_range.mp hj)))).trans ?_)
    simp; linarith
  have hu := norm_le_norm_sub_add (N:ℂ) (∑ j ∈ Finset.range N, z^j)
  rw [Complex.norm_natCast] at hu
  linarith

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma waves_lower (hd : 0 < δ) {x : X} (hx : ‖1-ph k 1*A.space 1 x‖ ≤ δ) :
    ((⌈(2*δ)⁻¹⌉₊:ℕ):ℝ)/2 ≤ ‖waves A k ⌈(2*δ)⁻¹⌉₊ x‖ := by
  rw [waves_apply]
  refine powers_lower (by rw [norm_mul,norm_ph,A.space_unit,one_mul]) hx ?_
  intro j hj
  have hl := Nat.lt_ceil.mp hj
  rw [← one_div,lt_div_iff₀ (by positivity)] at hl
  linarith

end Joint

end Kpz.ThermalPressure
