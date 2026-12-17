import Kpz.ThermalCurrent.Pairing
import Kpz.ThermalCurrent.Weak

/-!
# The lower current arc at positive temperature

For a cut with transported spin of norm \(O(s^2)\), a pairing of order
\(s\) with the current forces spectral mass near zero. We choose the size
of the auxiliary spin after estimating the part of the pairing away from
zero. This gives the frequency and momentum powers simultaneously.
-/

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ENNReal

namespace Kpz.ThermalCurrent

variable {X : ThermalTransport.Spectrum}

/-- The cut estimate of ue:eq:pair, in units of the susceptibility.
Only one cut for each sufficiently large integer size is required. -/
def Realization.CutOverlap {μ : Measure ℝ} (F : Realization μ)
    (k A B r : ℝ) (s₀ : ℕ) : Prop :=
  ∀ s : ℕ, s₀ ≤ s → |k| * (s:ℝ)^2 ≤ r →
    ∃ R : Cut F.V F.x, ‖R.b‖ ≤ B * (s:ℝ)^2 ∧ A * s ≤ ‖⟪F.x, R.b⟫_ℂ‖

/-- A static overlap uniform in the auxiliary size on its natural
momentum interval. This condition is imposed only on typical fibres. -/
def Overlap (I : ℝ → Measure ℝ) : Prop :=
  ∃ A B r : ℝ, 0 < A ∧ 0 < B ∧ 0 < r ∧ ∃ s₀ : ℕ,
    ∀ᵐ k, ∃ F : Realization (I k), F.CutOverlap k A B r s₀

/-- The integer size can be chosen on the same scale as the cost of the
pairing outside the frequency interval. -/
private lemma choose_size {A D t : ℝ} (ha : 0 < A) (hd : 0 < D)
    (ht : 1 ≤ t) (s₀ : ℕ) :
    ∃ s : ℕ, s₀ ≤ s ∧ 2 * D * t ≤ A * s ∧
      (s:ℝ) ≤ (s₀ + 2 * D / A + 1) * t := by
  have ht0 : 0 < t := by linarith
  let u : ℝ := (s₀ + 2 * D / A) * t
  have hu : 0 ≤ u := by unfold u; positivity
  have hl : (s₀:ℝ) ≤ u := by
    unfold u
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right
      (by positivity) ht)
  refine ⟨⌈u⌉₊, by exact_mod_cast hl.trans (Nat.le_ceil u), ?_, ?_⟩
  · have hu' : 2 * D / A * t ≤ u :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ht0.le
    rw [mul_comm A, ← div_le_iff₀ ha]
    simpa [div_mul_eq_mul_div] using hu'.trans (Nat.le_ceil u)
  · calc
      _ ≤ u + 1 := (Nat.ceil_lt_add_one hu).le
      _ ≤ u + t := by linarith
      _ = _ := by unfold u; ring

private lemma positive_mass {A B D L t s m : ℝ} (hb : 0 < B)
    (hd : 0 < D) (hl : 0 < L) (ht : 0 < t) (hs : 0 ≤ s)
    (hslo : 2 * D * t ≤ A * s) (hsup : s ≤ L * t)
    (hp : A * s ≤ √m * (B * s^2) + D * t) :
    (D / (B * L^2))^2 * (t^2)⁻¹ ≤ m := by
  have hm : D * t ≤ √m * (B * (L*t)^2) := by
    calc
      _ ≤ √m * (B * s^2) := by linarith
      _ ≤ _ := by gcongr
  have h' : D / (B * L^2) ≤ √m * t := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ht
    convert hm using 1
    ring
  have hm0 : 0 ≤ m := by
    by_contra! hn
    rw [Real.sqrt_eq_zero_of_nonpos hn.le, zero_mul] at h'
    exact not_le.mpr (by positivity) h'
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  simpa only [mul_pow, Real.sq_sqrt hm0] using
    pow_le_pow_left₀ (by positivity) h' 2

/-- Quantitative form before choosing the upper exponent. An upper power
\(a\) gives a lower power \(2(1-a)\), with the same momentum exponent. -/
theorem Overlap.arc_of_power (h : Overlap X.I) {M a : ℝ}
    (hM : 0 < M) (ha : a < 1)
    (hu : ∀ k w : ℝ, 0 < w → X.currentMass k w ≤ M * w ^ a) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : ℝ, 0 < w → w ≤ 1 → ∀ᵐ k,
      |k| ≤ c * w ^ (2*(1-a)) → c * w ^ (2*(1-a)) ≤ X.currentMass k w := by
  obtain ⟨A,B,r,hA,hB,hr,s₀,hF⟩ := h
  let D := shellCost M a
  have hD : 0 < D := shellCost_pos hM ha
  let L : ℝ := s₀ + 2 * D / A + 1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min (r / L^2) ((D / (B * L^2))^2), by positivity, fun w hw hw₁ => ?_⟩
  let t := w ^ (a-1)
  have ht : 1 ≤ t := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hw hw₁ (by linarith)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hpow : w ^ (2*(1-a)) = (t^2)⁻¹ := by
    rw [show 2*(1-a) = -((a-1)*2) by ring, Real.rpow_neg hw.le, Real.rpow_mul hw.le]
    norm_cast
  obtain ⟨s,hs,hlo,hup⟩ := choose_size hA hD ht s₀
  change (s:ℝ) ≤ L * t at hup
  filter_upwards [hF] with k hk
  intro hm
  rw [hpow] at hm ⊢
  have hkr : |k| * (s:ℝ)^2 ≤ r := by
    have hm' : |k| ≤ r / L^2 * (t^2)⁻¹ :=
      hm.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
    calc
      _ ≤ r / L^2 * (t^2)⁻¹ * (L*t)^2 := by gcongr
      _ = r := by field_simp
  obtain ⟨F,hF'⟩ := hk
  obtain ⟨R,hb,hsb⟩ := hF' s hs hkr
  have hu' (z : ℝ) (hz : 0 < z) : (F.spectral.sm F.x).real (Icc (-z) z) ≤ M * z ^ a := by
    rw [F.measure]
    exact hu k z hz
  have hp := R.pairing F.group F.spectral hM ha hu' hw
  rw [F.measure] at hp
  have hb' : A * s ≤ √(X.currentMass k w) * (B * (s:ℝ)^2) + D * t :=
    (hsb.trans hp).trans (add_le_add_left (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)) _)
  exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
    (positive_mass hB hD hL ht0 (by positivity) hlo hup hb')

/-- The lower half of un:eq:arcs for every momentum in the shrinking
interval, including zero. -/
theorem Overlap.arcs (h : Overlap X.I) (hc : Weak X.I)
    (hu : ThermalTransport.UpperArc X.currentMass) :
    ThermalTransport.Arcs X.currentMass := by
  refine ⟨hu, fun δ hδ => ?_⟩
  let a : ℝ := 2/3 - min δ (1/3)
  have ha : 0 < a := by unfold a; linarith [min_le_right δ (1/3)]
  have hb : a < 2/3 := by unfold a; linarith [lt_min hδ (by norm_num : (0:ℝ)<1/3)]
  obtain ⟨M,hM,hm⟩ := X.currentMass_bound hu ha hb
  obtain ⟨c,hc₀,hl⟩ := h.arc_of_power (X := X) hM (by linarith : a < 1) hm
  let p := 2*(1-a)
  let q := 2/3 + 2*δ
  have hpq : p ≤ q := by unfold p q a; linarith [min_le_left δ (1/3)]
  refine ⟨c / 2 ^ p / 2, 1, by positivity, one_pos, ?_⟩
  intro k w hw hw₁ hk
  have hw' : 0 < w/2 := by positivity
  have hstrict : c / 2 ^ p / 2 * w ^ q < c * (w/2) ^ p := by
    rw [Real.div_rpow hw.le (by norm_num)]
    calc
      _ < c / 2 ^ p * w ^ q := mul_lt_mul_of_pos_right (by
        have : 0 < c / 2 ^ p := by positivity
        linarith) (by positivity)
      _ ≤ c / 2 ^ p * w ^ p := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hw hw₁ hpq) (by positivity)
      _ = _ := by ring
  refine hstrict.le.trans (extend_lower hc (by linarith : w/2 < w) ?_ (hk.trans_lt hstrict))
  exact (hl (w/2) hw' (by linarith)).mono fun _ hj h' => hj h'.le

end Kpz.ThermalCurrent
