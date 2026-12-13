import Kpz.Profile.WaveContactSeparation

/-!
# Quantitative approach to the fusion endpoint

Each unit window of rapidities admits all bounded measurable tests
at once. The channel relaxation cancels the square of the momentum
under the stated threshold. Consequently the final estimate does
not increase with the size of the rapidity window.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


set_option maxRecDepth 4096

namespace Smear

lemma window_radius {s M : ℝ} (hs : 1 ≤ s) (hM : 1 ≤ M) :
    (1/10048:ℝ)/(s+M)^2 ∈ Ioc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr
    ((by norm_num : (1:ℝ)/10048 ≤ 1).trans (one_le_pow₀ (by linarith)))⟩

lemma endpoint_scale {N : ℝ} (hN : 10^8 ≤ N) :
    0 < (N⁻¹)^100 ∧ (N⁻¹)^100 ≤ 1 ∧
    1/2 ≤ 1-(N⁻¹)^400 ∧ 1-(N⁻¹)^400 ∈ Ico (0:ℝ) 1 ∧
    1-(1-(N⁻¹)^400) ≤ ((N⁻¹)^100)^4 := by
  have hn : 0 < N := by linarith
  have hi := inv_le_one_of_one_le₀ (by linarith : 1 ≤ N)
  have he := pow_le_pow_of_le_one (by positivity : 0 ≤ N⁻¹) hi (by decide : 1 ≤ 400)
  rw [pow_one] at he
  have hp : N⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; gcongr; linarith
  have h₁ : 0 < (N⁻¹)^400 := by positivity
  refine ⟨by positivity,pow_le_one₀ (by positivity) hi,by linarith,⟨by linarith,by linarith⟩,?_⟩
  rw [← pow_mul,sub_sub_cancel]

lemma endpoint_size {N s : ℝ} (hN : 10^8 ≤ N) (hs : s^8 ≤ N^9) :
    16*π*(6*((2*s)^16)^2*(N⁻¹)^100) ≤ ((N⁻¹)^30)^2 := by
  have hn : 0 < N := by linarith
  have ht : (N⁻¹)^100 * N^36 ≤ (N⁻¹)^60 / N^4 := by
    rw [inv_pow,inv_pow,← div_eq_inv_mul,← one_div,div_div,← pow_add]
    apply le_of_eq
    field_simp
  have hc : 16*π*6*2^32 ≤ N^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^8) hN 4
    linarith [pi_lt_d2]
  calc
    _ = 16*π*6*2^32*((N⁻¹)^100*(s^8)^4) := by ring
    _ ≤ N^4*((N⁻¹)^100*(N^9)^4) := by gcongr
    _ ≤ N^4*((N⁻¹)^60 / N^4) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [mul_div_cancel₀ _ (by positivity),← pow_mul]

end Smear

namespace JointRows

open Smear

variable [IsMarkovKernel κ]

lemma window_rate (J : JointRows hS q Q κ) {i : RowIndex d} (hs : d ≤ i.2+1)
    {M : ℝ} (hM : 1 ≤ M) :
    let s := (i.2:ℝ)+1
    Rate Q i M ((2*s)^16) ((1/10048)/(s+M)^2) := by
  intro s
  have hs₀ : 1 ≤ s := by unfold s; simp
  have hc := window_radius hs₀ hM
  have hb : 4*s^5 ≤ (2*s)^16 := by
    rw [mul_pow]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hs₀ (by decide)) (by positivity) (by positivity)
  refine Rate.mono ?_ hc.1 hb
  let R := exteriorRectangle (row_height i) (i.2+1)
  have he (u t : ℝ) (hu : |u| ≤ M) (ht : |t| ≤ 1) (l : ℕ) :
      let G := R.pairedAsGate (Nat.succ_pos _) (row_height_lt i) (Nat.succ_pos _) u t ht
      normalizedHS ((averageChannel G)^[l] (R.pairCharge Q)) ≤
        4*s^5 / (1+1/10048/(s+M)^2)^l := by
    intro G
    refine (J.channel_decay i hs u t ht l).trans ?_
    rw [← mul_one_div (4*s^5),show -(l:ℝ)/(10048*(s+|u|)^2) =
      -(l:ℝ)*(1/10048)/(s+|u|)^2 by rw [← div_div]; ring]
    exact mul_le_mul_of_nonneg_left (exp_geometric (by norm_num) hs₀ hu l) (by positivity)
  constructor
  · intro u t hu ht
    have hh := he u t hu ht 0
    dsimp only at hh
    rw [Function.iterate_zero_apply,pow_zero,div_one] at hh
    exact (Gate.norm_bn_le _ 0).trans hh
  intro u t hu ht x hx l
  unfold pairedCut
  dsimp only
  rw [inner_averaged_bn _ _ hx]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((Gate.norm_bn_le _ 0).trans (he u t hu ht l)) (norm_nonneg _))

namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)

attribute [local irreducible] pairPhase fused F

theorem fusion_window (hJ : J.Physical) (hq : trace q = 0)
    {N : ℝ} (hN : 10^8 ≤ N) {M : ℝ} (hM : 1 ≤ M)
    {i : RowIndex d} (hs : d ≤ i.2+1) (hs' : ((i.2:ℝ)+1)^8 ≤ N^9) :
    let t := 1-(N⁻¹)^400
    let s := (i.2:ℝ)+1
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ (1/10048)/(s+M)^2 →
      ∀ (a b : ℝ) (F : ℝ → ℂ), -M ≤ a → b ≤ M → b-a ≤ 1 →
        Measurable F → (∀ u ∈ Icc a b, ‖F u‖ ≤ 1) →
        (∫ z, ‖∫ u in Icc a b, F u *
          (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤ ((N⁻¹)^30)^2 := by
  intro t s
  have hs₀ : 1 ≤ s := by unfold s; simp
  obtain ⟨he,he',_,ht,h⟩ := endpoint_scale hN
  have hg := A.fusion_separation hJ hq hs ht he he' h
  have hr := J.window_rate hs hM
  have hρ := window_radius hs₀ hM
  refine simultaneous_windows (μ := brillouin) (fun k => κ k)
    (fun k z u => A.pairPhase (k,z) i u t - A.fused (k,z) i u)
    (fun _ => ((N⁻¹)^30)^2) (fun k => Dk k^2 ≤ (1/10048)/(s+M)^2) M
    (A.endpoint_measurable i t) (A.endpoint_bounded i ht) ?_
  intro a b f ha hb hw hm hf
  filter_upwards [A.smear_estimate hJ hq hg (by positivity) he hρ.1 hρ.2 hr
    (show Window a b M f from ⟨ha,hb,hw,hm,hf⟩)] with k hk hk'
  refine (hk hk').trans ((mul_le_mul_of_nonneg_right hk' (by positivity)).trans ?_)
  rw [mul_div_cancel₀ _ hρ.1.ne']
  exact endpoint_size hN hs'

end Continuation
end JointRows
end Kpz.Profile.Cut
