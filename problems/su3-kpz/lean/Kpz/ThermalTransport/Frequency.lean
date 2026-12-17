import Kpz.ThermalTransport.Powers
import Kpz.ThermalTransport.Spectrum

/-!
# Spin frequency exponents from the two current bounds

The moment of order $p>4/3$ has matching constant multiples of $k^2$,
even at finite temperature. For $p\le4/3$ we use the current lower
bound on a shrinking interval and an upper moment of order just above
$4/3$. This also treats the borderline without a regularity hypothesis
on the density of the current.
-/

noncomputable section

open Filter Real MeasureTheory Set
open scoped Topology ENNReal

namespace Kpz.ThermalTransport

/-- A convenient lower bound on the lattice gradient close to zero. -/
theorem gradient_lower {k : ℝ} (hk : |k| ≤ 1) : k^2/4 ≤ Dk k ^ 2 := by
  have h := Dk_ge k (by linarith)
  have h3 : |k|^3 ≤ |k| := by
    nlinarith [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg k) hk 2) (abs_nonneg k)]
  have hl : |k|/2 ≤ Dk k := by linarith [abs_nonneg k]
  have hs := pow_le_pow_left₀ (by positivity) hl 2
  rw [div_pow, sq_abs] at hs
  norm_num at hs
  exact hs

/-- Interpolation with the zeroth moment by splitting at a single frequency.
This does not require mass one. -/
theorem freqMoment_compare {μ : Measure ℝ} [IsFiniteMeasure μ] {p q a : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (ha : 0 < a)
    (hip : Integrable (fun ω : ℝ => |ω|^p) μ)
    (hiq : Integrable (fun ω : ℝ => |ω|^q) μ) :
    Transport.freqMoment μ p ≤ μ.real univ * a^p + a^(p-q) * Transport.freqMoment μ q := by
  have hi := (integrable_const (a^p) (μ := μ)).add (hiq.const_mul (a^(p-q)))
  have hb (ω : ℝ) : |ω|^p ≤ a^p + a^(p-q) * |ω|^q := by
    rcases le_total |ω| a with h | h
    · exact (rpow_le_rpow (abs_nonneg _) h hp.le).trans (le_add_of_nonneg_right (by positivity))
    have ht := rpow_le_rpow_of_nonpos ha h (sub_nonpos.mpr hpq)
    have hh := mul_le_mul_of_nonneg_right ht (rpow_nonneg (abs_nonneg ω) q)
    rw [← Real.rpow_add (ha.trans_le h), sub_add_cancel] at hh
    exact hh.trans (le_add_of_nonneg_left (by positivity))
  refine (integral_mono hip hi hb).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hiq.const_mul _), integral_const,
    integral_const_mul, smul_eq_mul]
  rfl

/-- A positive lower bound for a spin moment from a single current band. -/
theorem lower_from_band {S I : Measure ℝ} [IsFiniteMeasure S] {D w p : ℝ}
    (hward : S.withDensity (fun ω => ENNReal.ofReal (ω^2)) =
      ENNReal.ofReal (D^2) • I)
    (hS : Integrable (fun ω : ℝ => ω^2) S)
    (hp : 0 < p) (hp2 : p ≤ 2) :
    D^2 * I.real (Icc (-w) w) * w^(p-2) ≤ Transport.freqMoment S p := by
  have hi := Transport.integrable_freqMoment_le_two hp.le hp2 hS
  have hcomp (ω : ℝ) (hω : ω ∈ Icc (-w) w) : ω^2 * w^(p-2) ≤ |ω|^p := by
    rcases eq_or_ne ω 0 with rfl | hn
    · simp [Real.zero_rpow hp.ne']
    have h := rpow_le_rpow_of_nonpos (abs_pos.mpr hn) (abs_le.mpr hω)
      (sub_nonpos.mpr hp2)
    have hh := mul_le_mul_of_nonneg_left h (sq_nonneg ω)
    conv_rhs at hh => rw [← sq_abs ω, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hn)]
    rw [show 2 + (p-2) = p by ring] at hh
    exact hh
  calc _ = ∫ ω in Icc (-w) w, ω^2 * w^(p-2) ∂S := by
            rw [integral_mul_const, setIntegral_sq_of_ward hward _ measurableSet_Icc]
            rfl
    _ ≤ ∫ ω in Icc (-w) w, |ω|^p ∂S := setIntegral_mono_on
       ((hS.mul_const _).integrableOn) hi.integrableOn measurableSet_Icc hcomp
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)

theorem eventually_small_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ k : ℝ in 𝓝[≠] 0, |k|^a ≤ b := by
  have ht := ((Real.continuous_rpow_const ha.le).tendsto 0).comp
    (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds)
  have ht' : Tendsto (fun k : ℝ => |k|^a) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow ha.ne'] using ht
  exact ht'.eventually (ge_mem_nhds hb)

theorem eventually_small_momentum {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k : ℝ in 𝓝[≠] 0, |k| ≤ b :=
  (tendsto_abs_nhdsNE_zero.mono_right nhdsWithin_le_nhds).eventually (ge_mem_nhds hb)

namespace Spectrum

variable (X : Spectrum)

/-- A fixed annulus has positive current mass for every sufficiently small
momentum. In particular no continuity in momentum is needed here. -/
theorem current_annulus (hA : Arcs X.currentMass) :
    ∃ a b m : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧
      ∀ᶠ k in 𝓝[≠] (0:ℝ), m ≤ (X.I k).real (Icc (-b) b \ Icc (-a) a) := by
  obtain ⟨c,b,hc,hb,hL⟩ := hA.lower (1/6) (by norm_num)
  obtain ⟨C,hC,hU⟩ := X.currentMass_bound hA.upper (a := 1/3) (by norm_num) (by norm_num)
  let m := c*b/2
  have hm : 0 < m := by dsimp [m]; positivity
  let a := (m/C)^3
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : C * a^((1:ℝ)/3) = m := by
    dsimp only [a]
    rw [← Real.rpow_natCast (m/C) 3, ← Real.rpow_mul (by positivity)]
    norm_num
    exact mul_div_cancel₀ _ hC.ne'
  refine ⟨a,b,m,ha,hb,hm,?_⟩
  filter_upwards [eventually_small_momentum (mul_pos hc hb)] with k hk
  have hlo : c*b ≤ X.currentMass k b := by
    simpa only [show (2:ℝ)/3+2*(1/6)=1 by norm_num, Real.rpow_one] using
      hL k b hb le_rfl (by norm_num; exact hk)
  have hhi := (hU k a ha).trans ha'.le
  have hsub : Icc (-b) b ⊆ Icc (-a) a ∪ (Icc (-b) b \ Icc (-a) a) := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun hn => ⟨hx, hn⟩
  have h := (measureReal_mono (μ := X.I k) hsub).trans (measureReal_union_le ..)
  change (X.I k).real (Icc (-a) a) ≤ m at hhi
  change c*b ≤ (X.I k).real (Icc (-b) b) at hlo
  dsimp only [m] at hhi ⊢
  linarith

/-- The lower bound above the critical order has no exponent loss. -/
theorem spin_above_critical_lower (hA : Arcs X.currentMass) {p : ℝ} (hp : 4/3 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), c * k^2 ≤ Transport.freqMoment (X.S k) p := by
  obtain ⟨a,b,m,ha,hb,hm,hM⟩ := X.current_annulus hA
  obtain ⟨_,_,hI⟩ := X.current_power_bound hA.upper (r := p-2) (by linarith)
  let B := Icc (-b) b \ Icc (-a) a
  let d := min (a^(p-2)) (b^(p-2))
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨m*d/4, by positivity, ?_⟩
  filter_upwards [hM, eventually_small_momentum one_pos] with k hk hk1
  have hf := (hI k).1
  have hbnd : m*d ≤ ∫ ω, |ω|^(p-2) ∂X.I k := by
    calc m*d ≤ (X.I k).real B * d := mul_le_mul_of_nonneg_right hk hd.le
      _ = ∫ _ in B, d ∂X.I k := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ ∫ ω in B, |ω|^(p-2) ∂X.I k := by
        apply setIntegral_mono_on (integrable_const _).integrableOn hf.integrableOn
          (measurableSet_Icc.diff measurableSet_Icc)
        intro ω hω
        have hwlo : a < |ω| := lt_of_not_ge (fun ht => hω.2 (abs_le.mp ht))
        have hwhi : |ω| ≤ b := abs_le.mpr hω.1
        rcases le_total 0 (p-2) with h | h
        · exact (min_le_left _ _).trans (rpow_le_rpow ha.le hwlo.le h)
        · exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos (ha.trans hwlo) hwhi h)
      _ ≤ _ := setIntegral_le_integral hf (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)
  rw [Transport.freqMoment_of_ward (X.ward k) (by linarith : 0 < p),
    show m*d/4*k^2 = k^2/4*(m*d) by ring]
  exact mul_le_mul (gradient_lower hk1) hbnd (mul_pos hm hd).le (sq_nonneg _)
/-- The upper bound below and at the transition follows by comparing to a
moment of order just above $4/3$, split at $|k|^{3/2}$. -/
theorem spin_low_upper (hA : UpperArc X.currentMass) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 4/3) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ),
      Transport.freqMoment (X.S k) p ≤ C * |k|^(3*p/2-ε) := by
  let q := 4/3 + 2*ε/3
  have hq : 4/3 < q := by dsimp [q]; linarith
  obtain ⟨B,hB⟩ := X.spinBound
  obtain ⟨C,hC,hU⟩ := X.spin_above_critical hA hq
  refine ⟨|B|+C,by positivity,?_⟩
  filter_upwards [eventually_small_momentum one_pos,
    tendsto_abs_nhdsNE_zero.eventually self_mem_nhdsWithin] with k hk hk0
  have hk' : 0 < |k| := hk0
  let a := |k| ^ ((3:ℝ)/2)
  have ha : 0 < a := rpow_pos_of_pos hk' _
  have hpow : a^p ≤ |k|^(3*p/2-ε) := by
    dsimp only [a]
    rw [← Real.rpow_mul hk'.le]
    exact rpow_le_rpow_of_exponent_ge hk' hk (by linarith)
  have heq : a^(p-q) * (C*k^2) = C * |k|^(3*p/2-ε) := by
    dsimp only [a,q]
    rw [mul_left_comm, ← sq_abs k, ← Real.rpow_two, ← Real.rpow_mul hk'.le,
      ← Real.rpow_add hk']
    ring_nf
  have hu := freqMoment_compare hp (hp'.trans hq.le) ha (X.spin_integrable hA hp k)
    (X.spin_integrable hA (by linarith : 0 < q) k)
  rw [add_mul]
  apply hu.trans
  apply add_le_add
  · exact mul_le_mul ((hB k).trans (le_abs_self _)) hpow
      (rpow_nonneg ha.le _) (abs_nonneg _)
  · exact (mul_le_mul_of_nonneg_left (hU k) (rpow_nonneg ha.le _)).trans_eq heq

/-- At and below order $4/3$ use the lower estimate with
$w=|k|^{3/2-6\delta}$. The small positive slack in the exponent puts
the wave number in the lower arc for all sufficiently small $|k|$. -/
theorem spin_low_lower (hA : LowerArc X.currentMass) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 4/3) (ε : ℝ) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ),
      c * |k|^(3*p/2+ε) ≤ Transport.freqMoment (X.S k) p := by
  let δ := min (ε/11) (1/8)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hde : δ ≤ ε/11 := min_le_left ..
  have hd8 : δ ≤ 1/8 := min_le_right ..
  let a := (2:ℝ)/3 + 2*δ
  let b := (3:ℝ)/2 - 6*δ
  have hb : 0 < b := by dsimp [b]; linarith
  have hloss : 0 < 1 - b*a := by dsimp [b,a]; nlinarith [sq_nonneg δ]
  obtain ⟨c,w₀,hc,h₀,hL⟩ := hA δ hd
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_small_momentum one_pos,
    tendsto_abs_nhdsNE_zero.eventually self_mem_nhdsWithin,
    eventually_small_power hb h₀, eventually_small_power hloss hc] with k hk hk0 hw hkc
  have hk' : 0 < |k| := hk0
  let w := |k|^b
  have hw' : 0 < w := rpow_pos_of_pos hk' b
  have hkw : |k| ≤ c * w^a := by
    have h := mul_le_mul_of_nonneg_right hkc (rpow_nonneg hk'.le (b*a))
    rw [← rpow_add hk', sub_add_cancel, Real.rpow_one, Real.rpow_mul hk'.le] at h
    exact h
  have hI : c*w^a ≤ X.currentMass k w := hL k w hw' hw hkw
  have hE : 2+b*a+b*(p-2) ≤ 3*p/2+ε := by
    dsimp [a,b]
    nlinarith [mul_pos hp hd, sq_nonneg δ]
  calc
    _ ≤ c/4 * |k|^(2+b*a+b*(p-2)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hk' hk hE) (by positivity)
    _ = k^2/4 * (c*w^a) * w^(p-2) := by
      rw [Real.rpow_add hk', Real.rpow_add hk', Real.rpow_two, sq_abs,
        Real.rpow_mul hk'.le, Real.rpow_mul hk'.le]
      dsimp [w]
      ring
    _ ≤ (Dk k)^2 * X.currentMass k w * w^(p-2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (gradient_lower hk) hI
        (by positivity) (sq_nonneg _)) (by positivity)
    _ ≤ _ := lower_from_band (X.ward k) (X.spin_sq_integrable k) hp (by linarith)

/-- The third law in un:eq:laws, including order $4/3$. -/
theorem frequency_log_limit (hA : Arcs X.currentMass) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => log (Transport.freqMoment (X.S k) p) / log |k|)
      (𝓝[≠] (0:ℝ)) (𝓝 (min (3*p/2) 2)) := by
  rcases le_or_gt p (4/3) with hp' | hp'
  · rw [min_eq_left (by linarith : 3*p/2 ≤ 2)]
    exact log_limit_atZero tendsto_abs_nhdsNE_zero
      (X.spin_low_lower hA.lower hp hp') (X.spin_low_upper hA.upper hp hp')
  rw [min_eq_right (by linarith : 2 ≤ 3*p/2)]
  obtain ⟨c,hc,hL⟩ := X.spin_above_critical_lower hA hp'
  obtain ⟨C,hC,hU⟩ := X.spin_above_critical hA.upper hp'
  apply log_limit_atZero tendsto_abs_nhdsNE_zero
  · intro ε he
    refine ⟨c,hc,?_⟩
    filter_upwards [hL,eventually_small_momentum one_pos,
      tendsto_abs_nhdsNE_zero.eventually self_mem_nhdsWithin] with k hk hk1 hk0
    have h := rpow_le_rpow_of_exponent_ge (show 0 < |k| from hk0) hk1
      (show (2:ℝ) ≤ 2+ε by linarith)
    rw [Real.rpow_two,sq_abs] at h
    exact (mul_le_mul_of_nonneg_left h hc.le).trans hk
  · intro ε he
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_small_momentum one_pos,
      tendsto_abs_nhdsNE_zero.eventually self_mem_nhdsWithin] with k hk1 hk0
    have h := rpow_le_rpow_of_exponent_ge (show 0 < |k| from hk0) hk1
      (show 2-ε ≤ (2:ℝ) by linarith)
    rw [Real.rpow_two,sq_abs] at h
    exact (hU k).trans (mul_le_mul_of_nonneg_left h hC.le)

end Spectrum
end Kpz.ThermalTransport
