import Kpz.ThermalTransport.Packet

/-!
# Simultaneous control of a countable family of packets

For a square-summable family of physical errors, Fatou's lemma produces
a single subsequence at almost every momentum on which the total squared
packet error stays bounded. The subsequence can depend on momentum. The
bound is integrable, which will allow uniform estimates in the momentum
spaces to be used on finite physical packets.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

/-- Lengths along which all packets in a given comparison are tested. -/
structure Sampling where
  index : ℕ → ℕ
  tendsto : Tendsto index atTop atTop

namespace Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H)

/-- Total squared error in the packet at a given momentum. -/
private def total (v : ℕ → H) (N : ℕ) (k : ℝ) :=
  ∑' i, ENNReal.ofReal (‖E.packet k N (v i)‖^2)

private theorem total_measurable (v : ℕ → H) (N : ℕ) : Measurable (E.total v N) :=
  Measurable.tsum fun i => ((E.continuous_packet N (v i)).norm.pow 2).measurable.ennreal_ofReal

/-- An integrable majorant for the errors on a sequence of packets. -/
def envelope (v : ℕ → H) (k : ℝ) :=
  liminf (fun N => E.total v N k) atTop

theorem envelope_measurable (v : ℕ → H) : Measurable (E.envelope v) :=
  Measurable.liminf (E.total_measurable v)

private theorem total_integral (v : ℕ → H) (hv : Summable (fun i => ‖v i‖^2))
    (a : ℝ) {N : ℕ} (hN : 0 < N) :
    ∫⁻ k in Ioc a (a+2*Real.pi), E.total v N k =
      ENNReal.ofReal (∑' i, 2 * Real.pi * ‖v i‖^2) := by
  have hab : a ≤ a + 2*Real.pi := le_add_of_nonneg_right (by positivity)
  unfold total
  rw [lintegral_tsum (f := fun i k => ENNReal.ofReal (‖E.packet k N (v i)‖^2))
    (fun i => ((E.continuous_packet N (v i)).norm.pow 2).measurable.ennreal_ofReal.aemeasurable),
    ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (hv.mul_left _)]
  refine tsum_congr fun i => ?_
  rw [← E.integral_packet (v i) hN a, intervalIntegral.integral_of_le hab]
  have hcont : Continuous (fun k => ‖E.packet k N (v i)‖^2) :=
    (E.continuous_packet N (v i)).norm.pow 2
  exact (ofReal_integral_eq_lintegral_ofReal (μ := volume.restrict (Ioc a (a+2*Real.pi))) (f := fun k => ‖E.packet k N (v i)‖^2)
      (hcont.intervalIntegrable (μ := volume) a (a+2*Real.pi)).1
      (ae_of_all _ fun _ => sq_nonneg _)).symm

theorem envelope_finite (v : ℕ → H) (hv : Summable (fun i => ‖v i‖^2)) (a : ℝ) :
    ∫⁻ k in Ioc a (a+2*Real.pi), E.envelope v k ≠ ∞ := by
  apply ne_top_of_le_ne_top (show ENNReal.ofReal (∑' i, 2 * Real.pi * ‖v i‖^2) ≠ ∞ from ENNReal.ofReal_ne_top)
  refine (lintegral_liminf_le (E.total_measurable v)).trans ?_
  apply liminf_le_of_frequently_le'
  exact ((eventually_gt_atTop (0:ℕ)).mono fun N hN => (E.total_integral v hv a hN).le).frequently

theorem ae_envelope_finite (v : ℕ → H) (hv : Summable (fun i => ‖v i‖^2)) :
    ∀ᵐ k, E.envelope v k < ∞ := by
  have h (n : ℤ) : ∀ᵐ k, k ∈ Ioc (n:ℝ) (n+2*Real.pi) → E.envelope v k < ∞ := by
    rw [← ae_restrict_iff' measurableSet_Ioc]
    exact ae_lt_top (E.envelope_measurable v) (E.envelope_finite v hv n)
  filter_upwards [ae_all_iff.mpr h] with k hk
  apply hk (⌊k⌋-1)
  constructor
  · push_cast; linarith [Int.floor_le k]
  · push_cast; linarith [Int.lt_floor_add_one k,Real.pi_gt_three]

theorem integrable_envelope (v : ℕ → H) (hv : Summable (fun i => ‖v i‖^2)) (a : ℝ) :
    IntegrableOn (fun k => (E.envelope v k).toReal + 1) (Ioc a (a+2*Real.pi)) := by
  exact (integrable_toReal_of_lintegral_ne_top (E.envelope_measurable v).aemeasurable
    (E.envelope_finite v hv a)).add (integrableOn_const measure_Ioc_lt_top.ne)

theorem sampling {v : ℕ → H} {k : ℝ} (hk : E.envelope v k < ∞) :
    ∃ σ : Sampling, ∀ᶠ j in atTop, ∀ n,
      ‖E.packet k (σ.index j) (v n)‖^2 ≤ (E.envelope v k).toReal + 1 := by
  obtain ⟨s,hs,hs'⟩ := exists_seq_tendsto_liminf (u := fun N => E.total v N k) (f := atTop)
  refine ⟨⟨s,hs'⟩,?_⟩
  have h1 : E.envelope v k < ENNReal.ofReal ((E.envelope v k).toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,ENNReal.ofReal_toReal hk.ne,
      ENNReal.ofReal_one]
    exact ENNReal.lt_add_right hk.ne one_ne_zero
  filter_upwards [hs.eventually (gt_mem_nhds h1)] with j hj n
  have h2 : ENNReal.ofReal (‖E.packet k (s j) (v n)‖^2) ≤ E.total v (s j) k :=
    le_tsum (fun i => ENNReal.ofReal (‖E.packet k (s j) (v i)‖^2)) n
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (h2.trans hj.le)

end Equilibrium

end Kpz.ThermalTransport
