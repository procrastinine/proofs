module

public import Quench.Response.Propagation
public import Quench.Response.FrontSamples

/-!
# The common quench curve for a sequence of lattice spectra

A weighted limit, subquadratic mass and an exponential exterior bound
give locally uniform convergence of the unwindowed lattice response.
Both calibrations yield such a limit once the frequency-band estimates
and the two support tests are known. The tests of propagation and the
equal-time correlation are made only at the lattice sites.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped ContDiff

namespace Quench

variable {ι : Type*} {l : Filter ι} {ν : ι → Measure Lab} {N R : ι → ℝ}
  {B b c V C v x γ A : ℝ} {χ : ℝ → ℝ} {H : Set (ℝ × ℝ)}

theorem SamplingScale.of_growth (hR : ∀ i, 0 < R i) (ht : Tendsto R l atTop)
    (hv : 0 < v) (hz : ∀ i, ∀ᵐ q ∂ν i, |q.1| ≤ Real.pi*(v*R i))
    (hC : 0 ≤ C) (hb : b < 2)
    (hm : ∀ i, ν i univ ≤ ENNReal.ofReal (C * R i ^ b)) :
    SamplingScale ν (fun i => v*R i) l := by
  refine ⟨fun i => mul_pos hv (hR i),hz,?_⟩
  have he := ((tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp ht).const_mul (C / v^2)
  rw [mul_zero] at he
  refine squeeze_zero (fun _ => by positivity) (fun i => ?_) he
  have hi := hR i
  have h : (ν i).real univ ≤ C * R i ^ b :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hm i)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg (v * R i)))).trans_eq ?_
  dsimp only [Function.comp_apply]
  rw [neg_sub, Real.rpow_sub hi, Real.rpow_two]
  ring

theorem uniform_approximation {Y : Type*} {F G : ι → Y → ℂ}
    {g : Y → ℂ} {K : Set Y} {u : ι → ℝ}
    (hG : TendstoUniformlyOn G g l K)
    (hb : ∀ i, ∀ y ∈ K, ‖F i y - G i y‖ ≤ u i) (hu : Tendsto u l (𝓝 0)) :
    TendstoUniformlyOn F g l K := by
  rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
  intro ε hε
  filter_upwards [hG _ (half_pos hε),hu.eventually (gt_mem_nhds (half_pos hε))] with i hi hi'
  intro y hy
  have hd : dist (G i y) (F i y) ≤ u i := by rw [dist_comm,dist_eq_norm]; exact hb i y hy
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add (hi y hy) (hd.trans_lt hi')).trans_eq (add_halves _))

theorem WeightedLimit.latticeEndpoint [∀ i, IsFiniteMeasure (ν i)] {w : Lab → ℝ}
    (h : WeightedLimit ν l w (continuum γ x A)) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hH : IsCompact H) (hχ : ∀ y ∈ H, CoversCone χ γ y.2) :
    TendstoUniformlyOn (fun i => Quench.latticeEndpoint (ν i) (N i) χ)
      (fun y => A * curve x γ y.1 y.2) l H := by
  obtain ⟨D,hD,hb⟩ := packet_bound hs hk
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => 2 * D * (1+|y.1|)^2 * |y.2| * aliasMass) H by fun_prop)
  have ht := hn.growth.const_mul M
  rw [mul_zero] at ht
  refine uniform_approximation (h.quench hw he hx hx' hA hs hk hH hχ) ?_ ht
  intro i y hy
  exact (latticeEndpoint_error (hn.pos i) (hn.zone i) hs hk hD hb y).trans
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM y hy)) (by positivity))

/-- The signed-time loss per unit field converges locally uniformly in
the scaled momentum and signed observation time. -/
def QuenchLimit (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι) (x γ A : ℝ) : Prop :=
  ∀ H : Set (ℝ × ℝ), IsCompact H →
    TendstoUniformlyOn (fun i => latticeLoss (ν i) (N i)) (fun y => A * curve x γ y.1 y.2) l H

theorem WeightedLimit.quenchLimit [l.NeBot] [∀ i, IsFiniteMeasure (ν i)] {w : Lab → ℝ}
    (h : WeightedLimit ν l w (continuum γ x A)) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale ν N l) (ht : Tendsto N l atTop)
    (hp : ∀ i, Propagation (ν i) (N i) B b c V)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) :
    QuenchLimit ν N l x γ A := by
  intro K hK
  obtain ⟨i₀,_⟩ := (eventually_true (f := l)).exists
  obtain ⟨U₀,hU₀⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  let U := |U₀|
  have hU (y : ℝ × ℝ) (hy : y ∈ K) : |y.2| ≤ U := (hU₀ y hy).trans (le_abs_self _)
  let r := max (2*V*U + 2) ((1+|γ|) * U)
  have hr : 0 < r := by
    have hV := (hp i₀).speed
    have hu : 0 ≤ U := abs_nonneg _
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let ψ : ContDiffBump (0:ℝ) := ⟨r,r+1,hr,lt_add_one _⟩
  have hψ (X : ℝ) (hX : |X| ≤ r) : ψ X = 1 := by
    apply ψ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hX
  have hχ (y : ℝ × ℝ) (hy : y ∈ K) : CoversCone ψ γ y.2 := by
    intro X hX
    exact hψ _ ((hX.trans (mul_le_mul_of_nonneg_left (hU y hy) (by positivity))).trans
      (le_max_right _ _))
  have ht' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b c (hp i₀).rate).comp ht
  have hu : Tendsto (fun i => (N i)⁻¹ * (B * (N i)^b * Real.exp (-c*N i) * U * expSeries c))
      l (𝓝 0) := by
    simpa only [Function.comp_def,mul_assoc,zero_mul,mul_zero] using
      (tendsto_inv_atTop_zero.comp ht).mul (((ht'.const_mul B).mul_const U).mul_const (expSeries c))
  exact uniform_approximation (h.latticeEndpoint hw he hn hx hx' hA ψ.contDiff
    ψ.hasCompactSupport hK hχ) (fun i y hy =>
      (hp i).window_error ψ.hasCompactSupport (fun _ => ⟨ψ.nonneg,ψ.le_one⟩)
        (fun X hX => hψ X (hX.trans (le_max_left _ _))) y (hU y hy)) hu

theorem QuenchLimit.uniform (h : QuenchLimit ν N l x γ A) (hx : 0 < x) (hx' : x < 1)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i s => latticeLoss (ν i) (N i) (0,s))
      (fun s => ↑(A * lossAmplitude x * |s| ^ (2-2*x))) l K := by
  have hh := h _ ((isCompact_singleton (x := (0:ℝ))).prod hK)
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with i hi
  intro s hs
  simpa only [curve_zero hx hx',ofReal_mul,mul_assoc] using hi (0,s) ⟨rfl,hs⟩

end Quench
end
