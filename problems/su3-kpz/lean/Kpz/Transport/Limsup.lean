import Kpz.Transport.ConstantLevel
import Kpz.Transport.MomentumSpectral

/-! Upper limits in `ℝ≥0∞` for the two constant-level transport statements (kz:thm:const), and
the infinite upper limit of `I_0([-v,v])/v` (cor:current-zero). -/
noncomputable section
open Real Filter Set Matrix
open scoped ENNReal Topology
namespace Kpz.Main

open Kpz.Rows Kpz.Setting Kpz.ZeroMomentum
open Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

private lemma lower_limit {α : Type*} {l : Filter α} [NeBot l] {u : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ a < c, ∃ᶠ t in l, a ≤ u t) :
    ENNReal.ofReal c ≤ limsup (fun t => ENNReal.ofReal (u t)) l := by
  rw [le_limsup_iff']
  intro y hy
  have hfin := hy.trans_le (le_top : ENNReal.ofReal c ≤ ⊤)
  have hy' := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).2 hy
  rw [ENNReal.toReal_ofReal hc] at hy'
  exact (h y.toReal hy').mono fun t ht => (ENNReal.ofReal_toReal hfin.ne) ▸ ENNReal.ofReal_le_ofReal ht

/-- Constant-level time and frequency limsups for the concrete SU(d) chain. -/
theorem transport_limsups (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ENNReal.ofReal (11/36*csharp d) ≤
      limsup (fun t : ℝ => ENNReal.ofReal ((∑' x : ℤ, (x:ℝ)^2 * ct q t x) / t^((4:ℝ)/3))) atTop ∧
    ENNReal.ofReal (csharp d / 3) ≤
      limsup (fun v : ℝ => ENNReal.ofReal (psi (Ik q 0) v / v^((2:ℝ)/3))) (𝓝[>] 0) := by
  have hc := csharp_pos d
  constructor
  · apply lower_limit (by positivity)
    intro a ha
    exact ((second_moment_constant_level hd hH h0 ht ha).and_eventually (eventually_gt_atTop (0:ℝ))).mono
      fun t h => (le_div_iff₀ (rpow_pos_of_pos h.2 _)).2 h.1
  · apply lower_limit (by positivity)
    intro a ha
    apply (nhdsGT_basis (0:ℝ)).frequently_iff.mpr
    intro v₀ hv₀
    obtain ⟨v,hv,hv₁,h⟩ := momentum_spectral_limsup hd hH h0 ht ha v₀ hv₀
    exact ⟨v, ⟨hv,hv₁⟩, (le_div_iff₀ (rpow_pos_of_pos hv _)).2 h⟩

/-- cor:current-zero: the zero-momentum current measure satisfies
`limsup_{v ↓ 0} I_0([-v,v])/v = ∞`. -/
theorem current_zero (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    limsup (fun v : ℝ => ENNReal.ofReal (psi (Ik q 0) v / v)) (𝓝[>] 0) = ⊤ := by
  have hc := csharp_pos d
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have key := lower_limit (l := 𝓝[>] (0:ℝ)) (u := fun v => psi (Ik q 0) v / v) r.2 ?_
  · simpa using key
  intro a _
  apply (nhdsGT_basis (0:ℝ)).frequently_iff.mpr
  intro v₀ hv₀
  set b := csharp d / 6 with hbdef
  have hb : 0 < b := by positivity
  have hb3 : b < csharp d / 3 := by rw [hbdef]; linarith
  have hw : 0 < min v₀ ((b / (|a| + 1)) ^ 3) := lt_min hv₀ (by positivity)
  obtain ⟨v, hv, hvw, h⟩ := momentum_spectral_limsup hd hH h0 ht hb3 _ hw
  refine ⟨v, ⟨hv, lt_of_lt_of_le hvw (min_le_left _ _)⟩, ?_⟩
  have hp : 0 < v ^ ((1:ℝ)/3) := rpow_pos_of_pos hv _
  have hq : 0 < v ^ ((2:ℝ)/3) := rpow_pos_of_pos hv _
  have key : v ^ ((1:ℝ)/3) < b / (|a| + 1) := by
    have hlt : v < (b / (|a| + 1)) ^ 3 := lt_of_lt_of_le hvw (min_le_right _ _)
    calc v ^ ((1:ℝ)/3) < ((b / (|a| + 1)) ^ 3) ^ ((1:ℝ)/3) :=
          Real.rpow_lt_rpow hv.le hlt (by norm_num)
      _ = b / (|a| + 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e1 : a * v ^ ((1:ℝ)/3) ≤ b := by
    have h1 : |a| * v ^ ((1:ℝ)/3) ≤ |a| * (b / (|a| + 1)) :=
      mul_le_mul_of_nonneg_left key.le (abs_nonneg a)
    have h2 : |a| * (b / (|a| + 1)) ≤ b := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg a]
    have h3 : a * v ^ ((1:ℝ)/3) ≤ |a| * v ^ ((1:ℝ)/3) :=
      mul_le_mul_of_nonneg_right (le_abs_self a) hp.le
    linarith
  show a ≤ psi (Ik q 0) v / v
  rw [le_div_iff₀ hv]
  calc a * v = (a * v ^ ((1:ℝ)/3)) * v ^ ((2:ℝ)/3) := by
        rw [mul_assoc, ← rpow_add hv]; norm_num
    _ ≤ b * v ^ ((2:ℝ)/3) := mul_le_mul_of_nonneg_right e1 hq.le
    _ ≤ psi (Ik q 0) v := h

end Kpz.Main
