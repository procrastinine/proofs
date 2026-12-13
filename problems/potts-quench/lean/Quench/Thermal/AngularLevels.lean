module

public import Quench.Thermal.AngularFront

/-!
# Passing the front to the two level matrices

In each tower the centered packet is an ordinary sine and cosine
test with alternating signs. The inverse quadratic bound justifies
its triangular partial sums without boundary values on the sides
of the square.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex Quench.Tower

variable {τ : Measure Transfer} {o : Offsets} {a b : ℝ} {f g : ℝ → ℝ}

theorem interior_packet_integrable (hf : Interior f) (u : ℝ) :
    Integrable (fun x => wave u x * (f x:ℂ)) volume := by
  have hc := hf.smooth.continuous
  refine (hc.integrable_of_hasCompactSupport (μ := volume) hf.compact).norm.mono'
    (by unfold wave;fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul,norm_wave,one_mul,norm_real]

theorem interior_integral (hf : Interior f) (F : ℝ → ℝ) :
    (∫ x in -π..π, f x * F x) = ∫ x, F x * f x := by
  rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  intro x hx
  have hz : f x = 0 := by
    by_contra hh
    exact hx (Ioo_subset_Ioc_self (hf.inside (subset_tsupport f hh)))
  rw [hz,zero_mul]

theorem interior_packet_re (hf : Interior f) (u : ℝ) :
    (packet f u).re = ∫ x in -π..π, f x * Real.cos (u*x) := by
  have hh := integral_re (interior_packet_integrable hf u)
  rw [interior_integral hf (fun x => Real.cos (u*x))]
  simpa only [RCLike.re_to_complex,re_mul_ofReal,wave,exp_ofReal_mul_I_re,packet] using hh.symm

theorem interior_packet_im (hf : Interior f) (u : ℝ) :
    (packet f u).im = ∫ x in -π..π, f x * Real.sin (u*x) := by
  have hh := integral_im (interior_packet_integrable hf u)
  rw [interior_integral hf (fun x => Real.sin (u*x))]
  simpa only [RCLike.im_to_complex,im_mul_ofReal,wave,exp_ofReal_mul_I_im,packet] using hh.symm

theorem level_center (ha : 0 ≤ a) (i j : ℕ) :
    firstWave (level a (i,j)) = i+a ∧ secondWave (level a (i,j)) = -(j+a) := by
  rw [firstWave,secondWave,level_height ha,level_spin]
  constructor <;> ring

theorem level_signal (ha : 0 ≤ a) (hf : Interior f) (hg : Interior g) (i j : ℕ) :
    (centerPacket f g (level a (i,j))).im =
      (2*π)^2 * Tower.commutator a f g i j := by
  have he := level_center ha i j
  rw [centerPacket,he.1,he.2,mul_im,wave,exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,level_spin]
  simp only [sub_mul,Real.sin_sub_nat_mul_pi,Real.sin_nat_mul_pi,mul_zero,zero_mul,add_zero,
    Real.cos_sub_nat_mul_pi,Real.cos_nat_mul_pi,mul_im,interior_packet_re hf,interior_packet_re hg,
    interior_packet_im hf,interior_packet_im hg,neg_mul,Real.cos_neg,Real.sin_neg,mul_neg,
    intervalIntegral.integral_neg,Tower.commutator,sine,Tower.cosine]
  have hπ := Real.pi_pos
  field_simp
  ring

theorem TransferGrowth.layer_partial (h : TransferGrowth τ b) (hb : b < 2)
    (ha : 0 ≤ a) (hf : Interior f) (hg : Interior g) :
    Tendsto (fun n => (2*π)^2 * cut (levelMass τ a) (Tower.commutator a f g) n)
      atTop (𝓝 (layerSum τ a (fun p => (centerPacket f g p).im))) := by
  let F (p : Transfer) := (centerPacket f g p).im
  have hs := (layer_summable ha (show Integrable F τ from (h.packet hb hf hg).im)).hasSum
  have ht : Tendsto (fun n => ∑ i ∈ triangle n, layer τ a F i)
      atTop (𝓝 (layerSum τ a F)) := hs.comp triangle_limit
  refine ht.congr (fun n => ?_)
  rw [cut,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [layer,term]
    unfold F
    rw [show i = (i.1,i.2) from rfl,level_signal ha hf hg]
    ring

theorem AngularFront.locality (h : AngularFront τ) (ho : TwoOffsets τ o)
    (hg : TransferGrowth τ b) (hb : b < 2) :
    Locality o (levelMass τ o.α) (levelMass τ o.β) := by
  intro f g hf hg'
  have h₁ := hg.layer_partial hb o.positive.le hf hg'
  have h₂ := hg.layer_partial hb o.β_pos.le hf hg'
  have ht := h₁.add h₂
  rw [← ho.integral (show Integrable (fun p => (centerPacket f g p).im) τ from
    (hg.packet hb hf hg').im),h f g hf hg'] at ht
  have hh := ht.div_const ((2*π)^2)
  simpa only [← mul_add,mul_div_cancel_left₀ _ (by positivity : (2*π)^2 ≠ 0),zero_div] using hh

end Quench.Thermal
end
