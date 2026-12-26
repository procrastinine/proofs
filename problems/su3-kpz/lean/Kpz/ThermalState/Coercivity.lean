import Kpz.ThermalState.DualSum

/-!
# A uniform lower bound on spin fluctuations

For every finite inverse temperature the spin covariance has a
volume-independent lower bound. The proof works for an arbitrary
nearest-neighbour interaction and a traceless spin. It also allows us
to subtract any observable supported outside the chosen sites. In
particular the same estimate holds for centred fluctuations.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {d n : ℕ} [NeZero d]

variable (η : Bond d) (β : ℝ) (q : One d)

/-- The same constant applies to every choice of sites and amplitudes. -/
def coercivityConstant := ‖ntr (qᴴ * q)‖^2 / (3 * (dualBound η β q)^2)

theorem coercivityConstant_pos (hne : q ≠ 0) : 0 < coercivityConstant η β q := by
  have hr := re_ntr_conjTranspose_mul_self_pos q hne
  have ht : 0 < ‖ntr (qᴴ * q)‖ := lt_of_lt_of_le hr
    ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  exact div_pos (sq_pos_of_pos ht)
    (mul_pos (by norm_num) (sq_pos_of_pos (dualBound_pos η β q hne)))

private theorem cancel_amplitude {a z c e : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (he : 0 ≤ e)
    (h : (a*z)^2 ≤ c*a*e) : z^2 / c * a ≤ e := by
  rcases ha.eq_or_lt with h₀ | hp
  · rw [← h₀, mul_zero]
    exact he
  rw [div_mul_eq_mul_div, div_le_iff₀ hc]
  apply le_of_mul_le_mul_left _ hp
  convert h using 1 <;> ring

variable (s : Finset (Fin (n+1))) (f : Fin (n+1) → ℂ)

/-- A lower bound on spin fluctuations in every state in which the dual spins decorrelate exponentially. It is
not affected by the subtraction of an arbitrary observable on the complementary sites. -/
theorem coercive_gram {H : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ} (hH : Hᴴ = H) {C : ℝ} (hC : 0 < C)
    (hg : ∀ i j, ‖gibbs H β (dual H i β q * (dual H j β q)ᴴ)‖ ≤ C^2 * (1/2) ^ (offset i j).natAbs)
    (hq : trace q = 0) {B : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ} (hB : ∀ i ∈ s, (siteMU i).Comm B) :
    let Q := weightedSpin s q f - B
    ‖ntr (qᴴ * q)‖^2 / (3 * C^2) * amplitudeSq s f ≤ (gibbs H β (Qᴴ * Q)).re := by
  let D := weightedDual H β s q f
  let Q := weightedSpin s q f - B
  have hQ := gibbs_nonneg H Q β hH
  have h := gibbs_cauchy H Dᴴ Q β hH
  rw [conjTranspose_conjTranspose] at h
  have he : gibbs H β (D * Q) = (amplitudeSq s f:ℂ) * ntr (qᴴ*q) :=
    weightedDual_pair_sub H β s q f hH hq hB
  have ha := amplitudeSq_nonneg s f
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha] at h
  exact cancel_amplitude ha (mul_pos (by norm_num) (sq_pos_of_pos hC))
    hQ (h.trans (mul_le_mul_of_nonneg_right (weightedDual_gram β s q f hg) hQ))

/-- Uniform lower bound even after subtraction of an arbitrary
observable on the complementary sites. -/
theorem coercive_sub (hq : trace q = 0) (hne : q ≠ 0)
    {B : Matrix (Cfg d (n+1)) (Cfg d (n+1)) ℂ} (hB : ∀ i ∈ s, (siteMU i).Comm B) :
    let Q := weightedSpin s q f - B
    coercivityConstant η β q * amplitudeSq s f ≤ (gibbs (η.HZ 0 (n+1)) β (Qᴴ * Q)).re :=
  coercive_gram β q s f (η.HZ_conjTranspose _ _) (dualBound_pos η β q hne) (fun i j => dual_gram η i β q hq j) hq hB

/-- The ordinary spin second moment. -/
theorem coercive (hq : trace q = 0) (hne : q ≠ 0) :
    let Q := weightedSpin s q f
    coercivityConstant η β q * amplitudeSq s f ≤ (gibbs (η.HZ 0 (n+1)) β (Qᴴ * Q)).re := by
  simpa only [sub_zero] using coercive_sub η β q s f hq hne (B := 0)
    (fun i _ => Kpz.Setting.comm_zero i)

/-- The spin covariance. No symmetry of the interaction is needed. -/
theorem coercive_centered (hq : trace q = 0) (hne : q ≠ 0) :
    let H := η.HZ 0 (n+1)
    let Q := centered H β (weightedSpin s q f)
    coercivityConstant η β q * amplitudeSq s f ≤ (gibbs H β (Qᴴ * Q)).re :=
  coercive_sub η β q s f hq hne (fun i _ => (siteMU i).comm_smul _ (siteMU i).comm_one)

/-- In particular the fluctuation per site of any growing interior
window has a strictly positive lower bound. -/
theorem coercive_window (hq : trace q = 0) (hne : q ≠ 0) (n : ℕ) :
    coercivityConstant η β q ≤ fluctuation η q β n := by
  rw [fluctuation, le_div_iff₀ (window_size_pos n)]
  simpa only [amplitudeSq, weightedSpin, blockSpin, chainH, one_smul, norm_one, one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one] using
    coercive η β q (window n) (fun _ => 1) hq hne

variable {N : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {η : Bond d}
    {v : Fin N → ℝ} {C : ℝ → ℤ → ℝ} {T K ρ β : ℝ}

/-- The lower bound passes to the bulk sum by local convergence and
spatial decay of the two-spin correlation. -/
theorem LocalEstimates.coercive (E : LocalEstimates V η v C T K ρ)
    (hv : V.act v ≠ 0) (hβ : |β| ≤ T) :
    coercivityConstant η β (V.act v) ≤ spatialSum C β :=
  ge_of_tendsto (E.tendsto_fluctuation hβ)
    (Eventually.of_forall (coercive_window η β (V.act v) (V.trace_act v) hv))

theorem spatialSum_pos (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ)
    (hv : V.act v ≠ 0) (β : ℝ) : 0 < spatialSum C β := by
  obtain ⟨K,ρ,E⟩ := hstat |β|
  exact lt_of_lt_of_le (coercivityConstant_pos η β (V.act v) hv) (E.coercive hv le_rfl)

end Kpz.ThermalState
