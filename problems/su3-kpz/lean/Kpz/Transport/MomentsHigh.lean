import Kpz.Transport.MomentsInverse
import Kpz.Transport.MomentsLower
import Kpz.Transport.CurrentMoments

/-!
# lem:current-moments(ii), (iii) and the moments `∫ |ω|^r dI_k`

For every chain with constants `c : LConsts` (namespace `Kpz.LaxChain`), and for the regular ones
(`LChain.Regular`, which records lem:current-moments(i)) where the moment bounds are needed;
the permutation chain is the instance (namespace `Kpz.Transport`, through `swap_regular`).

* `current_power_bound`: `∫ |ω|^r dI_k` is bounded uniformly in `k` for `r > -2/3`.
* `current_zero_null` (lem:current-moments(ii)): `I_k({0}) = 0`.
* `current_annulus` (lem:current-moments(iii)): `I_k({a < |ω| < b}) ≥ ι/2` for every `k`.
* `ward_moment`: `m_p(k) = D_k² ∫ |ω|^{p-2} dI_k`.
* `current_lower_power`, `freq_moment_supercritical` (thm:freq-moments(v) for `p > 4/3`).
-/

noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology ENNReal

namespace Kpz.Transport

/-- `∫ |ω|^p dS = D² ∫ |ω|^{p-2} dI` when `ω² dS = D² dI`. -/
theorem freqMoment_of_ward {S I : Measure ℝ} {D : ℝ}
    (hw : S.withDensity (fun ω => ENNReal.ofReal (ω ^ 2)) = ENNReal.ofReal (D ^ 2) • I)
    {p : ℝ} (hp : 0 < p) :
    freqMoment S p = D^2 *(∫ ω : ℝ, |ω|^(p-2) ∂I) := by
  let f := fun ω : ℝ => ENNReal.ofReal (ω^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have htop : ∀ᵐ ω ∂S, f ω < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hh := integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable htop (fun ω : ℝ => |ω|^(p-2))
  have hmul (ω : ℝ) : (f ω).toReal • |ω|^(p-2) = |ω|^p := by
    dsimp only [f]
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rcases eq_or_ne ω 0 with rfl | hn
    · simp [Real.zero_rpow hp.ne']
    rw [← sq_abs ω, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hn)]; congr 1; ring
  simp_rw [hmul] at hh
  change (∫ ω, |ω|^p ∂S) = _
  rw [← hh,show S.withDensity f = _ from hw,
    integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]

end Kpz.Transport

namespace Kpz.LaxChain

open Kpz.Transport

/-- `∫ |ω|^r dI_k` is bounded uniformly in `k` for `r > -2/3`. -/
theorem current_power_bound (c : LConsts) (M : ℕ → ℝ) {r : ℝ} (hr : -(2/3) < r) :
    ∃ C : ℝ, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H), X.Regular M → ∀ k : ℝ,
      Integrable (fun ω : ℝ => |ω|^r) (X.I k) ∧ (∫ ω : ℝ, |ω|^r ∂X.I k) ≤ C := by
  rcases lt_or_ge r 0 with hn | hp
  · obtain ⟨C, hC⟩ := current_negative_moment_bound c hn hr
    exact ⟨C, fun H _ _ _ X _ k => hC H X k⟩
  obtain ⟨n, hn⟩ := exists_nat_ge r
  have hf (ω : ℝ) : |ω|^r ≤ 1 + |ω|^(2*n) := by
    rcases le_total |ω| 1 with hl | hl
    · linarith [Real.rpow_le_one (abs_nonneg ω) hl hp, pow_nonneg (abs_nonneg ω) (2*n)]
    · have hu : r ≤ ((2*n : ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      have := Real.rpow_le_rpow_of_exponent_le hl hu
      rw [Real.rpow_natCast] at this
      linarith
  refine ⟨c.ι + M n, fun H _ _ _ X hR k => ?_⟩
  haveI := X.isFiniteMeasure_I k
  obtain ⟨hi,hU⟩ := hR.moment n k
  have hm := (integrable_const (1:ℝ) (μ := X.I k)).add hi
  have hf' : Integrable (fun ω : ℝ => |ω|^r) (X.I k) := hm.mono' (by fun_prop) (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hf ω)
  refine ⟨hf', (integral_mono hf' hm hf).trans ?_⟩
  change (∫ ω, (1:ℝ) + |ω|^(2*n) ∂X.I k) ≤ c.ι + M n
  rw [integral_add (integrable_const _) hi, integral_const, smul_eq_mul, X.real_I_univ k, mul_one]
  linarith

theorem current_small_mass (c : LConsts) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H) (k : ℝ), (X.I k (Icc (-a) a)).toReal ≤ ε := by
  obtain ⟨C,h⟩ := current c (1/3) (by norm_num) (by norm_num)
  let x := ε / (|C|+1)
  have hx : 0 < x := div_pos hε (by positivity)
  refine ⟨x^3, pow_pos hx _,fun H _ _ _ X k => ?_⟩
  have hh := h H X k (x^3) (pow_pos hx _)
  have he : (x^3)^((1:ℝ)/3) = x := by rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.le]; norm_num
  rw [he] at hh
  refine hh.trans ?_
  dsimp [x]
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hε.le]

variable {c : LConsts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **lem:current-moments(ii)**: `I_k({0}) = 0` for every `k`. -/
theorem current_zero_null (X : LChain c H) (k : ℝ) : X.I k {0} = 0 := by
  haveI := X.isFiniteMeasure_I k
  have hu : (X.I k {0}).toReal ≤ 0 := by
    apply le_of_forall_gt
    intro ε hε
    obtain ⟨a,ha,h⟩ := current_small_mass c (half_pos hε)
    have hm := measureReal_mono (μ := X.I k) (show ({0}:Set ℝ) ⊆ Icc (-a) a by
      intro x hx; obtain rfl := Set.mem_singleton_iff.mp hx; exact ⟨by linarith,ha.le⟩)
    exact (hm.trans (h H X k)).trans_lt (half_lt_self hε)
  exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hu ENNReal.toReal_nonneg) |>.resolve_right
    (measure_ne_top _ _)

theorem current_ae_ne_zero (X : LChain c H) (k : ℝ) : ∀ᵐ ω ∂X.I k, ω ≠ 0 := by
  rw [ae_iff]
  simpa using current_zero_null X k

/-- `m_p(k) = D_k² ∫ |ω|^{p-2} dI_k` (eq:ward). -/
theorem ward_moment (X : LChain c H) {p : ℝ} (hp : 0 < p) (k : ℝ) :
    freqMoment (X.S k) p = (Dk k)^2 *(∫ ω : ℝ, |ω|^(p-2) ∂X.I k) :=
  freqMoment_of_ward (X.ward k) hp

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- **lem:current-moments(iii)**: `I_k({a < |ω| < b}) ≥ ι/2` for every `k`. -/
theorem current_annulus (c : LConsts) (M : ℕ → ℝ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (X : LChain c H), X.Regular M → ∀ k : ℝ,
      c.ι/2 ≤ (X.I k {ω : ℝ | a < |ω| ∧ |ω| < b}).toReal := by
  have hι := c.ι_pos
  obtain ⟨a,ha,hlo⟩ := current_small_mass c (by positivity : (0:ℝ) < c.ι/4)
  let C := M 1
  let b := max a (4*|C|/c.ι+1)+1
  have hab : a < b := by dsimp [b]; linarith [le_max_left a (4*|C|/c.ι+1)]
  have h4 : 0 ≤ 4*|C|/c.ι := by positivity
  have hb : 1 ≤ b := by dsimp [b]; linarith [le_max_right a (4*|C|/c.ι+1)]
  have hbC : 4*|C|/c.ι ≤ b := by dsimp [b]; linarith [le_max_right a (4*|C|/c.ι+1)]
  have hCC : C ≤ b^2*(c.ι/4) := by
    have h1 : 4*|C|/c.ι*(c.ι/4) = |C| := by field_simp
    have h2 : b ≤ b^2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right (hbC.trans h2) (by positivity : (0:ℝ) ≤ c.ι/4)
    linarith [le_abs_self C]
  refine ⟨a,b,ha,hab,fun H _ _ _ X hR k => ?_⟩
  haveI := X.isFiniteMeasure_I k
  let μ := X.I k
  have hU := hlo H X k
  obtain ⟨hi,hh⟩ := hR.moment 1 k
  have hT := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun x : ℝ => pow_nonneg (abs_nonneg x) (2*1))) hi (b^2)
  let R := {ω : ℝ | b ≤ |ω|}
  let B := {ω : ℝ | a < |ω| ∧ |ω| < b}
  have hs : R ⊆ {x : ℝ | b^2 ≤ |x|^(2*1)} := by
    intro x hx
    exact pow_le_pow_left₀ (zero_le_one.trans hb) hx 2
  have hm := measureReal_mono (μ := μ) hs
  have hhigh : μ.real R ≤ c.ι/4 := by
    have h1 := (mul_le_mul_of_nonneg_left hm (sq_nonneg b)).trans (hT.trans hh)
    have hb' : 0 < b^2 := sq_pos_of_pos (zero_lt_one.trans_le hb)
    apply le_of_mul_le_mul_left _ hb'
    linarith
  have hcov : Bᶜ ⊆ Icc (-a) a ∪ R := by
    intro ω hw
    by_cases hlo' : |ω| ≤ a
    · exact Or.inl (abs_le.mp hlo')
    · exact Or.inr (le_of_not_gt (fun h => hw ⟨lt_of_not_ge hlo', h⟩))
  have hmB : MeasurableSet B := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)
  have hh' := (measureReal_mono (μ := μ) hcov).trans (measureReal_union_le _ _)
  rw [measureReal_compl hmB] at hh'
  have hmass : μ.real univ = c.ι := X.real_I_univ k
  change μ.real (Icc (-a) a) ≤ c.ι/4 at hU
  change c.ι/2 ≤ μ.real B
  linarith

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem current_lower_power (c : LConsts) (M : ℕ → ℝ) {r : ℝ} (hr : -(2/3) < r) :
    ∃ l : ℝ, 0 < l ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (X : LChain c H), X.Regular M → ∀ k : ℝ,
      l ≤ ∫ ω : ℝ, |ω|^r ∂X.I k := by
  obtain ⟨a,b,ha,hab,H⟩ := current_annulus c M
  obtain ⟨U,hU⟩ := current_power_bound c M hr
  let m := min (a^r) (b^r)
  have hm0 : 0 < m := lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos (ha.trans hab) _)
  refine ⟨c.ι/2*m,mul_pos (half_pos c.ι_pos) hm0,fun H' _ _ _ X hR k => ?_⟩
  haveI := X.isFiniteMeasure_I k
  let B := {ω : ℝ | a < |ω| ∧ |ω| < b}
  have hm : MeasurableSet B := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)
  have hmass := H H' X hR k
  have hi := (hU H' X hR k).1
  calc c.ι/2*m ≤ (X.I k).real B * m := mul_le_mul_of_nonneg_right hmass hm0.le
    _ = ∫ _ in B, m ∂X.I k := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ ω in B, |ω|^r ∂X.I k := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm
      (fun x hx => by
        rcases le_total 0 r with h | h
        · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hx.1.le h)
        · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans hx.1) hx.2.le h))
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg x) _)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- thm:freq-moments(v) for `p > 4/3`: `m_p(k) ≍ D_k²`, for every `k`. -/
theorem freq_moment_supercritical (c : LConsts) (M : ℕ → ℝ) {p : ℝ} (hp : 4/3 < p) :
    ∃ l U : ℝ, 0 < l ∧ l ≤ U ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (X : LChain c H), X.Regular M → ∀ k : ℝ,
      l*(Dk k)^2 ≤ freqMoment (X.S k) p ∧ freqMoment (X.S k) p ≤ U*(Dk k)^2 := by
  have hr : -(2/3) < p-2 := by linarith
  obtain ⟨U,H⟩ := current_power_bound c M hr
  obtain ⟨l,hl,T⟩ := current_lower_power c M hr
  refine ⟨l,max l U,hl,le_max_left _ _,fun H' _ _ _ X hR k => ?_⟩
  rw [ward_moment X (by linarith) k,mul_comm l,mul_comm (max l U)]
  exact ⟨mul_le_mul_of_nonneg_left (T H' X hR k) (sq_nonneg _),
    mul_le_mul_of_nonneg_left ((H H' X hR k).2.trans (le_max_right _ _)) (sq_nonneg _)⟩

end Kpz.LaxChain

namespace Kpz.Transport

open Kpz.Setting Kpz.LaxChain

variable {d : ℕ} [NeZero d]

theorem current_power_bound (hd : 2 ≤ d) {r : ℝ} (hr : -(2/3) < r) :
    ∃ M : ℝ, ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      Integrable (fun ω : ℝ => |ω|^r) (Ik q k) ∧ (∫ ω : ℝ, |ω|^r ∂Ik q k) ≤ M := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨M, hM⟩ := LaxChain.current_power_bound (toL c) _ hr
  refine ⟨M, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, hR, hI, -, -⟩ := hX q hqH hq0 hq
  exact hI ▸ hM _ X hR k

theorem current_small_mass (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      (Ik q k (Icc (-a) a)).toReal ≤ ε := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨a, ha, h⟩ := LaxChain.current_small_mass (toL c) hε
  refine ⟨a, ha, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, -, hI, -, -⟩ := hX q hqH hq0 hq
  exact hI ▸ h _ X k

theorem current_zero_null (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (k : ℝ) : Ik q k {0} = 0 := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨X, -, hI, -, -⟩ := hX q hqH hq0 hq
  exact hI ▸ LaxChain.current_zero_null X k

theorem current_ae_ne_zero (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) (k : ℝ) : ∀ᵐ ω ∂Ik q k, ω ≠ 0 := by
  rw [ae_iff]
  simpa using current_zero_null hd hqH hq0 hq k

theorem current_annulus (hd : 2 ≤ d) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      1 ≤ (Ik q k {ω : ℝ | a < |ω| ∧ |ω| < b}).toReal := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨a, b, ha, hab, h⟩ := LaxChain.current_annulus (toL c) _
  refine ⟨a, b, ha, hab, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, hR, hI, -, -⟩ := hX q hqH hq0 hq
  have := h _ X hR k
  rw [hI] at this
  exact (by norm_num : (1:ℝ) = 2/2).trans_le this

theorem ward_moment {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    {p : ℝ} (hp : 0 < p) (k : ℝ) :
    freqMoment (Sk q k) p = (Dk k)^2 *(∫ ω : ℝ, |ω|^(p-2) ∂Ik q k) :=
  freqMoment_of_ward (Sk_ward hqH hq0 hq k) hp

theorem current_lower_power (hd : 2 ≤ d) {r : ℝ} (hr : -(2/3) < r) :
    ∃ l : ℝ, 0 < l ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      l ≤ ∫ ω : ℝ, |ω|^r ∂Ik q k := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨l, hl, h⟩ := LaxChain.current_lower_power (toL c) _ hr
  refine ⟨l, hl, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, hR, hI, -, -⟩ := hX q hqH hq0 hq
  exact hI ▸ h _ X hR k
end Kpz.Transport
namespace Kpz.Main

open Kpz.Setting Kpz.LaxChain
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem frequency_moment_supercritical (hd : 2 ≤ d) {p : ℝ} (hp : 4/3 < p) :
    ∃ l U : ℝ, 0 < l ∧ l ≤ U ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k : ℝ,
      l*(Dk k)^2 ≤ freqMoment (Sk q k) p ∧ freqMoment (Sk q k) p ≤ U*(Dk k)^2 := by
  obtain ⟨c, -, hX⟩ := swap_regular hd
  obtain ⟨l, U, hl, hlU, h⟩ := LaxChain.freq_moment_supercritical (toL c) _ hp
  refine ⟨l, U, hl, hlU, fun q hqH hq0 hq k => ?_⟩
  obtain ⟨X, hR, -, hS, -⟩ := hX q hqH hq0 hq
  exact hS ▸ h _ X hR k
end Kpz.Main
