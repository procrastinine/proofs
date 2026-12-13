import Kpz.Profile.JetDeficit
import Kpz.Profile.WaveContactPrices
import Kpz.Profile.WaveContactRisk
import Kpz.Profile.WaveContactBand
import Kpz.Profile.WaveExchangePhysical

/-!
# Averaging the two fusion channels with explicit dependence on d

The physical exchange controls the error of the lifted phase. The
other terms are the real changes in height, width and rapidity. All
bounds hold on one set of full momentum measure, including for a
reference rapidity and a test chosen separately on each fibre.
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


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]


open Jet Angle

theorem channel_angular (hJ : J.Physical) (hq : trace q = 0) :
    ∀ᵐ k ∂brillouin, ∀ (i : RowIndex d), d ≤ i.2+1 → ∀ (u t : ℝ), 0 ≤ t → t < 1 →
      let s := (i.2:ℝ)+1
      let W := log (Chain.radius d (i.2+1))
      Integrable (fun z => Angle.defect (A.H (k,z) i u t)) (κ k) ∧
      (∫ z, |Angle.defect (A.H (k,z) i u t)| ∂κ k) + (∫ z, A.penalty (k,z) i u t ∂κ k) ≤
        angularPrice d (log (2*d)) (log (2*s)) W (-log (1-t)) * (Dk k^2*(s+|u|)^2) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro hs
  have hd₀ := S.two_le
  have hδ := (Chain.radius_bounds hd₀ hs).1
  filter_upwards [A.contact_bounds hJ hq hs hδ (A.physical_difference hJ hq hs)]
    with k hk u t ht ht' s W
  obtain ⟨hi,hp,_,_,he,hh⟩ := hk u t ht ht'
  refine ⟨hi,?_⟩
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd₀
  have hs' : 2 ≤ s := by unfold s; exact_mod_cast hd₀.trans hs
  let B := contactFactor d s u (Dk k)
  let L := log (2*s)
  let M := -log (1-t)
  have hB : 0 ≤ B := contactFactor_nonneg hd' hs' u (Dk k)
  have hL : 0 ≤ L := zero_le_one.trans (contact_log hs')
  have hM : 0 ≤ M := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  rw [add_comm]
  refine le_trans (b := 10^16*B*(L+W^2/12+42/100*M) +
    10^9*Dk k^2*(s+|u|)^2*L*(L+M)*M) ?_ (le_of_eq ?_)
  · rcases lt_or_ge (Dk k^2) (contactRate s u) with h|h
    · exact (hh h).trans (le_add_of_nonneg_right (by positivity))
    refine add_le_add (hp.trans ?_) (he h)
    change 5*10^15*B*(L+W^2/12) ≤ _
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hB)
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  unfold B L M contactFactor angularPrice
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem uniform_channel (hJ : J.Physical) (hq : trace q = 0)
    (hd : 10^250 ≤ d) {N : ℝ} (hN : (2*d)^80000 ≤ N) :
    ∀ᵐ k ∂brillouin, ∀ i : RowIndex d, 2*d ≤ i.2+1 → ((i.2:ℝ)+1)^8 ≤ N^9 →
      ∀ (u x : ℝ) (Z : Jet.Test Ω),
        let t := 1-(N⁻¹)^400
        let φ := fun z => A.angle (k,z) i x
        |Strip.sides (A.affineTest k i Z φ) t u -
          (A.realRows.response k Z).outward i.1 i.2 u - A.discrepancy k i Z φ t u| ≤
          3*10^18*log (2*d)*log N^2*(1+log N/10^11)*d*Dk k^2*
            ((i.2:ℝ)+1+|x|)^2*(1+|u-x|)^4 := by
  have hd' : (10:ℝ)^250 ≤ d := by exact_mod_cast hd
  have hd₀ : (10:ℝ)^10 ≤ d := by linarith only [hd']
  obtain ⟨hn,hK,hR⟩ := channel_size hd' (m := 80000) le_rfl hN
  have hR' : 40000000 ≤ log N := by linarith only [hK,hR]
  obtain ⟨_,_,ht,ht',_⟩ := Smear.endpoint_scale hn
  filter_upwards [A.regular hJ,A.channel_angular hJ hq,A.uniform_increments,A.edge_control]
    with k hr ha hw he i hs hs' u x Z t φ
  let s := (i.2:ℝ)+1
  let L := log (2*s)
  let W := log (Chain.radius d (i.2+1))
  let M := 400*log N
  let C := angularPrice d (log (2*d)) L W M
  let Y := Dk k^2*((s+|x|)^2*(1+|u-x|)^4)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hds : d ≤ i.2+1 := by omega
  have hs₀ : 2 ≤ s := by unfold s; exact_mod_cast S.two_le.trans hds
  obtain ⟨hL,hL'⟩ := channel_width hs₀ hR' hs'
  have hW : W^2 ≤ (log N/7300)^2 := by
    unfold W Chain.radius
    rw [Nat.cast_succ]
    exact channel_radius (by linarith only [hd₀]) hR' hR hL hL'
  have hM : -log (1-t) = M := by
    unfold t M
    rw [sub_sub_cancel,log_pow,log_inv]
    norm_num
  have hC : 0 ≤ C := angularPrice_nonneg (Nat.cast_nonneg _)
    (by linarith only [hK]) (zero_le_one.trans hL) (by unfold M; linarith only [hR']) _
  have hcost := channel_price hd₀ (by linarith only [hK] : 1 ≤ log (2*d)) hL
    (by linarith only [hR'] : 1 ≤ log N) hL' hW
  obtain ⟨hi,hp⟩ := ha i hds u t ht'.1 ht'.2
  rw [hM] at hp
  obtain ⟨hint,hb⟩ := uniform_risk hw.1 hw.2.1 he i hs u
  have hg := hw.2.2 i hds u x
  simp_rw [← A.angle_change] at hg
  have hc := hr.channel_integrals (A.measurable_angle k i x) (hr.angle_int Z i x)
    (lt_of_lt_of_le (by norm_num) ht) ht'.2 Z u hi hg.1 hint
  obtain ⟨h₁,h₂⟩ := channel_transfer (x := x) (u := u) (show 1 ≤ s by linarith only [hs₀])
  have h₃ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (Dk k))
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Dk k))
  have h₅ : 0 ≤ L := zero_le_one.trans hL
  have hg' := hg.2.trans (show _ ≤ 800000*d*L*Y by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₄
      (by positivity : 0 ≤ 800000*d*L))
    unfold L s
    ring)
  have hb' := hb.trans (show _ ≤ 1760000*d*L*Y by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃
      (by positivity : 0 ≤ 1760000*d*L))
    unfold L s
    ring)
  have hp' := hp.trans (mul_le_mul_of_nonneg_left h₃ hC)
  refine hc.trans ((add_le_add (add_le_add hp'
    (mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ) ≤ 24)))
    (mul_le_mul_of_nonneg_left hb' (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hcost hY).trans_eq ?_)
  · change C*Y + 24*(800000*d*L*Y) + 2*(1760000*d*L*Y) ≤ (C+30000000*d*L)*Y
    linarith only [show 0 ≤ d*L*Y by positivity]
  unfold Y s
  ring


end Continuation
end JointRows
end Kpz.Profile.Cut
