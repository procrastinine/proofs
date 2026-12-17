import Kpz.ThermalState.Geometry

/-!
# From local correlation estimates to the bulk susceptibility

We state the static estimates used at a cut directly on site and bond
observables. The energies, charges and ordered pairs in the thermal
identities are extensive, whereas the estimates below involve a
bounded number of local insertions. The decay parameter can be chosen
arbitrarily close to one.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Frobenius Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

/-- The infinite-volume zero-momentum static spin variance. -/
def spatialSum (C : ℝ → ℤ → ℝ) (β : ℝ) := ∑' z, C β z

/-- Short notation for the spin on a site of a chain of radius `n+1`. -/
def spin (V : Rep G (Fin d)) (v : Fin N → ℝ) {n : ℕ} (x : Fin (edges n+1)) :=
  loc x (V.act v)

/-- One term of the ordered-pair commutator across a cut. -/
def pairTerm (V : Rep G (Fin d)) (v : Fin N → ℝ) (a : Fin N)
    {n : ℕ} (x y : Fin (edges n+1)) :=
  loc x (adM (V.act v) (adM (V.T a) (V.act v))) * loc y (V.T a)

/-- Local hypotheses used to evaluate the Yangian overlap. Here `T`
bounds the absolute inverse temperature. A factor `ρ^n` is used when
the insertions or boundaries are separated by a fixed fraction of
the box. The factor three in the bulk bound allows the same `ρ` to
bound the summable tails after such a rescaling. -/
structure LocalEstimates (V : Rep G (Fin d)) (η : Bond d) (v : Fin N → ℝ)
    (C : ℝ → ℤ → ℝ) (T K ρ : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  /-- Exponential decay in separation in the bulk. -/
  bulk : ∀ β, |β| ≤ T → ∀ z : ℤ, |C β z| ≤ K * ρ ^ (3*z.natAbs)
  /-- Two-point convergence with at least one spin in the middle half. -/
  pair : ∀ β, |β| ≤ T → ∀ n (i j : Fin (edges n+1)),
    innerLeft n ≤ i → i ≤ innerRight n →
    ‖gibbs (chainH η n) β (spin V v i * spin V v j) - (C β (offset i j):ℂ)‖ ≤ K * ρ^n
  /-- A centred interior bond, a spin and the thermal translate of the end difference. -/
  inner : ∀ β, |β| ≤ T → ∀ n, ∀ j ∈ interior n, ∀ x ∈ Iio (cut n), ∀ u ∈ Set.Icc (0:ℝ) 1,
    ‖strip (chainH η n) β (endSpin (V.act v) n)
      (centered (chainH η n) β (chainBond η j) * spin V v x) u‖ ≤ K * ρ^n
  /-- A discarded bond with a pair straddling the physical cut. -/
  outer : ∀ β, |β| ≤ T → ∀ n, ∀ j ∈ (interior n)ᶜ, ∀ a : Fin N,
    ∀ x ∈ Iio (cut n), ∀ y ∈ Ici (cut n),
    ‖connected (chainH η n) β (chainBond η j) (pairTerm V v a x y)‖ ≤ K * ρ^n
  /-- A local current with the thermal translate of the end difference. -/
  boundary : ∀ β, |β| ≤ T → ∀ n, ∀ u ∈ Set.Icc (0:ℝ) 1,
    ‖strip (chainH η n) β (endSpin (V.act v) n) (chainJ η (V.act v) n) u‖ ≤ K * ρ^n

/-- Absolute mass of the comparison kernel on the lattice. -/
def geomMass (ρ : ℝ) := ∑' z : ℤ, ρ ^ z.natAbs

theorem geom_summable {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun z : ℤ => ρ ^ z.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [Int.natAbs_neg, Int.natAbs_natCast]
  exact ⟨summable_geometric_of_lt_one hρ hρ₁, summable_geometric_of_lt_one hρ hρ₁⟩

theorem geomMass_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ geomMass ρ :=
  tsum_nonneg fun _ => pow_nonneg hρ _

section SmallSets

theorem norm_box_sum {m : ℕ} (s : Finset (Fin m)) {a : ℝ} (ha : 0 ≤ a)
    {f : Fin m → ℂ} (hf : ∀ i ∈ s, ‖f i‖ ≤ a) : ‖∑ i ∈ s, f i‖ ≤ (m : ℝ) * a := by
  have hc : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  calc
    _ ≤ ∑ _ ∈ s, a := norm_sum_le_of_le s hf
    _ = (s.card : ℝ) * a := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

theorem norm_edges_sum (s : Finset (Fin (edges n))) {a : ℝ} (ha : 0 ≤ a)
    {f : Fin (edges n) → ℂ} (hf : ∀ i ∈ s, ‖f i‖ ≤ a) :
    ‖∑ i ∈ s, f i‖ ≤ ((edges n+1:ℕ) : ℝ) * a :=
  (norm_box_sum s ha hf).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) ha)

end SmallSets

namespace LocalEstimates

variable {v : Fin N → ℝ} {C : ℝ → ℤ → ℝ} {T K ρ β : ℝ} (E : LocalEstimates V η v C T K ρ)

include E in
lemma majorant (hβ : |β| ≤ T) (z : ℤ) :
    |C β z| ≤ K * ρ ^ z.natAbs := by
  exact (E.bulk β hβ z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one E.rho_nonneg E.rho_lt_one.le (by omega)) E.K_nonneg)

include E in
theorem summable (hβ : |β| ≤ T) : Summable (C β) :=
  ((geom_summable E.rho_nonneg E.rho_lt_one).mul_left K).of_norm_bounded
    (fun z => (Real.norm_eq_abs _).trans_le (E.majorant hβ z))

include E in
theorem tail (hβ : |β| ≤ T) (s : Finset ℤ)
    (hs : ∀ z : ℤ, z ∉ s → n ≤ 2 * z.natAbs) :
    ‖spatialSum C β - ∑ z ∈ s, C β z‖ ≤ (K * ρ^n) * geomMass ρ := by
  let g : ℤ → ℝ := fun z => if z ∈ s then C β z else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := s)
    (fun z hz => ite_eq_right hz)
  have hsum : ∑' z, g z = ∑ z ∈ s, C β z := by
    rw [tsum_eq_sum (s := s) (fun z hz => show g z = 0 from ite_eq_right hz)]
    exact sum_congr rfl (fun z hz => ite_eq_left hz)
  have hbd (z : ℤ) : ‖C β z - g z‖ ≤ K * ρ^n * ρ^z.natAbs := by
    have hk := E.K_nonneg
    have hr := E.rho_nonneg
    by_cases hz : z ∈ s
    · rw [show g z = C β z from ite_eq_left hz, sub_self, norm_zero]
      positivity
    · rw [show g z = 0 from ite_eq_right hz, sub_zero, Real.norm_eq_abs, mul_assoc, ← pow_add]
      have := hs z hz
      exact (E.bulk β hβ z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr E.rho_lt_one.le (by omega)) hk)
  rw [spatialSum, ← hsum, ← (E.summable hβ).tsum_sub hg, geomMass, ← tsum_mul_left]
  have hs' := ((E.summable hβ).sub hg).norm
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hbd
    ((geom_summable E.rho_nonneg E.rho_lt_one).mul_left _))

end LocalEstimates

/-- A polynomial number of local errors still vanishes exponentially. -/
theorem boxCost_tendsto_zero (k : ℕ) {K ρ : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ ρ) (hr' : ρ < 1) :
    Tendsto (fun n => ((edges n+1:ℕ):ℝ)^k * (K * ρ^n)) atTop (𝓝 0) := by
  refine squeeze_zero' (f := fun n : ℕ => ((edges n+1:ℕ):ℝ)^k * (K * ρ^n))
    (Eventually.of_forall fun n => by positivity)
    (g := fun n => (5^k * K) * ((n:ℝ)^k * ρ^n)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h : ((edges n+1:ℕ):ℝ) ≤ (5:ℝ) * n := by
      exact_mod_cast (show edges n + 1 ≤ 5*n by unfold edges; omega)
    calc
      _ ≤ ((5:ℝ)*n)^k * (K * ρ^n) := by gcongr
      _ = _ := by rw [mul_pow]; ring
  · simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one k hr hr').const_mul (5^k*K)

def pairCost (K ρ : ℝ) (n : ℕ) :=
  ((edges n+1:ℕ):ℝ) * (K * ρ^n) + (K * ρ^n) * geomMass ρ +
    ((edges n+1:ℕ):ℝ) * (2 * (K * ρ^n))

theorem pairCost_tendsto_zero {K ρ : ℝ} (hk : 0 ≤ K) (hr : 0 ≤ ρ) (hr' : ρ < 1) :
    Tendsto (pairCost K ρ) atTop (𝓝 0) := by
  have h₀ := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul K
  have h₁ := boxCost_tendsto_zero 1 hk hr hr'
  have h₂ := boxCost_tendsto_zero 1 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hk) hr hr'
  unfold pairCost
  simpa only [pow_one, mul_assoc, mul_zero, zero_mul, add_zero] using
    (h₁.add (h₀.mul_const (geomMass ρ))).add h₂

namespace LocalEstimates

variable {v : Fin N → ℝ} {C : ℝ → ℤ → ℝ} {T K ρ β : ℝ} (E : LocalEstimates V η v C T K ρ)

include E in
theorem site_sum {m : ℕ} (hβ : |β| ≤ T) (i : Fin (edges n+1))
    (hi : innerLeft n ≤ i) (hi' : i ≤ innerRight n) (s : Finset (Fin (edges n+1)))
    (hs : ∀ z : ℤ, z ∉ s.image (offset i) → m ≤ 2 * z.natAbs) :
    ‖gibbs (chainH η n) β (spin V v i * ∑ j ∈ s, spin V v j) - (spatialSum C β:ℂ)‖ ≤
      ((edges n+1:ℕ):ℝ) * (K * ρ^n) + (K * ρ^m) * geomMass ρ := by
  let c := ∑ z ∈ s.image (offset i), C β z
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c:ℂ) _).trans (add_le_add ?_ ?_)
  · unfold c
    rw [Finset.mul_sum, gibbs_sum, sum_image (offset_injective i).injOn, Complex.ofReal_sum,
      ← Finset.sum_sub_distrib]
    exact norm_box_sum s (mul_nonneg E.K_nonneg (pow_nonneg E.rho_nonneg _))
      (fun j _ => E.pair β hβ n i j hi hi')
  · rw [← Complex.ofReal_sub, Complex.norm_real, norm_sub_rev]
    exact E.tail hβ _ hs

include E in
theorem interior_pair (hβ : |β| ≤ T) (n : ℕ) :
    ‖gibbs (chainH η n) β (innerSpin (V.act v) n * chainQ (V.act v) n) -
      (spatialSum C β:ℂ)‖ ≤ pairCost K ρ n := by
  rw [innerSpin, Matrix.sub_mul, gibbs_sub, sub_right_comm]
  refine norm_sub_le_of_le
    (E.site_sum (m := n) hβ (innerLeft n) le_rfl (inner_le n) (Iio (cut n)) ?_) ?_
  · intro z hz
    by_contra! h
    apply hz
    apply left_contains
    unfold margin
    omega
  · have hk := E.K_nonneg
    have hr := E.rho_nonneg
    rw [chainQ, left, Finset.mul_sum, gibbs_sum]
    apply norm_box_sum _ (by positivity)
    intro j hj
    let z := offset (innerRight n) j
    have hz : n ≤ 2 * z.natAbs := offset_away hj
    have hterm : ‖(C β z:ℂ)‖ ≤ K * ρ^n := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (E.bulk β hβ z).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr E.rho_lt_one.le (by omega)) hk)
    rw [two_mul]
    exact (norm_le_norm_sub_add _ (C β z:ℂ)).trans
      (add_le_add (E.pair β hβ n _ _ (inner_le n) le_rfl) hterm)

include E in
theorem tendstoUniformlyOn_pair :
    TendstoUniformlyOn (fun n b => gibbs (chainH η n) b
      (innerSpin (V.act v) n * chainQ (V.act v) n))
      (fun b => (spatialSum C b:ℂ)) atTop {b | |b| ≤ T} := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(pairCost_tendsto_zero E.K_nonneg E.rho_nonneg E.rho_lt_one).eventually
    (gt_mem_nhds hε)] with n hn
  intro b hb
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (E.interior_pair hb n) hn

include E in
theorem continuousOn_spatialSum : ContinuousOn (spatialSum C) {b | |b| ≤ T} := by
  have hc := E.tendstoUniformlyOn_pair.continuousOn <|
    Frequently.of_forall fun n => (continuous_gibbs _ _
      (chain_Hermitian η n)).continuousOn
  exact Complex.continuous_re.comp_continuousOn hc

end LocalEstimates

theorem continuous_spatialSum {v : Fin N → ℝ} {C : ℝ → ℤ → ℝ}
    (hstat : ∀ T : ℝ, ∃ K ρ, LocalEstimates V η v C T K ρ) :
    Continuous (spatialSum C) := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  obtain ⟨K, ρ, E⟩ := hstat (|b|+1)
  apply E.continuousOn_spatialSum.continuousAt
  filter_upwards [(continuous_abs.continuousAt (x := b)).eventually
    (gt_mem_nhds (by linarith : |b| < |b|+1))] with b' hb'
  exact le_of_lt (show |b'| < |b|+1 from hb')

end Kpz.ThermalState
