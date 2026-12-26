import Kpz.ModeExclusion.BrownianControl
import Kpz.ModeExclusion.AiryResampling

/-!
# A second moment for the height at the origin

On the j-th unit interval the expected tenth power of the noise
grows at most like the fifth power of j+1. A starting point can
raise the height only if the noise there offsets the parabola.
This lets us spend eight powers on summability and keep two powers
to control the height.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal RealInnerProductSpace

namespace Kpz.ModeExclusion

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : Ω → ℝ → ℝ} {H : ℝ → Ω → ℝ → ℝ} {r : ℝ}


namespace Envelope

private lemma high_point {s u L : ℝ} {j : ℕ} (hu : 1 ≤ |u|) (hs : s^2 ≤ |u|)
    (hj : (j:ℝ) ≤ |s|) (hb : u^10 / ((j:ℝ)+1)^8 ≤ L) :
    u^2 ≤ 2^8 * L := by
  have he : (j:ℝ)+1 ≤ 2*|u| := by nlinarith [sq_abs s,sq_nonneg (|s|-1)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((j:ℝ)+1)^8)
  calc
    _ ≤ u^2 * (2*|u|)^8 := by gcongr
    _ = 2^8 * u^10 := by rw [mul_pow,Even.pow_abs (by decide : Even 8)]; ring
    _ ≤ 2^8 * L * ((j:ℝ)+1)^8 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hb) (by positivity)

private lemma maximum_sq {f : ℝ → ℝ} {y L : ℝ} (hy : IsLUB (Set.range fun s => f s - s^2) y)
    (hb : ∀ s : ℝ, (f s)^10 / ((⌊|s|⌋₊:ℝ)+1)^8 ≤ L) :
    y^2 ≤ 1 + 2^8 * L := by
  have hp : 0 ≤ L := le_trans (by positivity) (hb 0)
  have hpt (s : ℝ) (hs : s^2 ≤ |f s|) : |f s| ≤ Real.sqrt (1 + 2^8*L) := by
    apply Real.le_sqrt_of_sq_le
    rcases le_total 1 |f s| with ht|ht
    · rw [sq_abs]
      exact (high_point ht hs (Nat.floor_le (abs_nonneg _)) (hb s)).trans
        (le_add_of_nonneg_left zero_le_one)
    · nlinarith [abs_nonneg (f s)]
  rw [← sq_abs]
  apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mp
  rw [abs_le]
  constructor
  · have hu : f 0 - 0^2 ≤ y := hy.1 ⟨0,rfl⟩
    linarith [hpt 0 (by simp),neg_le_abs (f 0)]
  · apply hy.2
    rintro _ ⟨s,rfl⟩
    rcases le_total (s^2) |f s| with hs|hs
    · linarith [hpt s hs,le_abs_self (f s),sq_nonneg s]
    · linarith [le_abs_self (f s),Real.sqrt_nonneg (1+2^8*L)]

theorem height {F : Ω → ℝ → ℝ} {C : ℝ} {Y : Ω → ℝ} (hf : Envelope μ F C)
    (hm : AEMeasurable Y μ)
    (hy : ∀ᵐ ω ∂μ, IsLUB (Set.range fun s => F ω s - s^2) (Y ω)) : MemLp Y 2 μ := by
  choose M _ hi he hu using hf
  let A := fun (j : ℕ) ω => M j ω / ((j:ℝ)+1)^8
  have ha (j : ℕ) : Integrable (A j) μ := (hi j).div_const _
  have hn (j : ℕ) : 0 ≤ᵐ[μ] A j := by
    filter_upwards [hu j] with ω hω
    exact div_nonneg ((show 0 ≤ (F ω j)^10 by positivity).trans
      (hω j (by simp) (by simp))) (by positivity)
  have hb (j : ℕ) : (∫ ω, A j ω ∂μ) ≤ C * (1 / ((j:ℝ)+1)^3) := by
    unfold A
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (he j) (by positivity)).trans (le_of_eq ?_)
    field_simp
  have hs : Summable fun j : ℕ => 1 / ((j:ℝ)+1)^3 := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 3))
  obtain ⟨L,_,hl,_,hp⟩ := integrable_majorant ha hn hb (hs.mul_left C)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((integrable_const (1:ℝ)).fun_add (hl.const_mul (2^8:ℝ))).mono'
    (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hy,hp,ae_all_iff.mpr hu] with ω hω hL hw
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply maximum_sq hω
  intro s
  exact (div_le_div_of_nonneg_right
    (hw _ s (Nat.floor_le (abs_nonneg _)) (Nat.lt_floor_add_one _).le)
    (by positivity)).trans (hL _)

end Envelope

namespace Height

variable {K : Ω → ℝ → ℝ → ℝ}

theorem AiryTransition.moment (hk : AiryTransition μ H K) (h : Scaling μ H) :
    MemLp (fun ω => H 1 ω 0-H 0 ω 0) 2 μ := by
  obtain ⟨C,hc,ha⟩ := hk.moments
  have hb := (h.initial.control 0 le_rfl).envelope SpatialBrownian.momentCost_nonneg
  have he := hb.add ((ha 0).envelope hc)
  have hm := (h.scale 1 one_pos 0 0 1 one_pos).aemeasurable_fst.fst
  apply he.height hm
  filter_upwards [hk.formula] with ω hw
  simpa only [anchored,zero_add,initial_zero,sub_zero,← add_assoc,add_sub_cancel_right] using hw 0

end Height

end Kpz.ModeExclusion
