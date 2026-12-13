module

public import Quench.Response.Sparse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.LiminfLimsup

/-!
# A thermal cylinder can determine the plane

The comparison parameter tends to zero only after sending the
observation length to infinity. No convergence rate in the length
is needed, even when the admissible lengths are very sparse.
-/

@[expose] public section
noncomputable section
open Filter Topology Real

namespace Quench.Sparse

/-- A multiplicative comparison with arbitrarily small relative error.
The inner limits and the relative errors may depend on the outer parameter. -/
theorem two_limits {α ι : Type*} {l : Filter α} {p : Filter ι} [p.NeBot]
    {f : α → ℝ} {F : ι → α → ℝ} {w a b : ι → ℝ} {x : ℝ}
    (hw : Tendsto w p (𝓝 x)) (ha : Tendsto a p (𝓝 1)) (hb : Tendsto b p (𝓝 1))
    (hc : ∀ᶠ t in p, Tendsto (F t) l (𝓝 (w t)) ∧
      ∀ᶠ i in l, a t * F t i ≤ f i ∧ f i ≤ b t * F t i) :
    Tendsto f l (𝓝 x) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have haf : Tendsto (fun t => a t * w t) p (𝓝 x) := by
      simpa only [one_mul] using ha.mul hw
    obtain ⟨t, ht, hF, h⟩ := ((haf.eventually_const_lt hy).and hc).exists
    filter_upwards [h, (hF.const_mul (a t)).eventually_const_lt ht] with i hi h'
    exact h'.trans_le hi.1
  · intro y hy
    have hbf : Tendsto (fun t => b t * w t) p (𝓝 x) := by
      simpa only [one_mul] using hb.mul hw
    obtain ⟨t, ht, hF, h⟩ := ((hbf.eventually_lt_const hy).and hc).exists
    filter_upwards [h, (hF.const_mul (b t)).eventually_lt_const ht] with i hi h'
    exact hi.2.trans_lt h'

theorem cylinder_ratio {y : ℝ} (hy : 0 < y) (d : ℝ) :
    Tendsto (fun t : ℝ => (sinh (y*t) / sinh t)^(-d)) (𝓝[>] 0) (𝓝 (y^(-d))) := by
  have h1 : Tendsto (fun t : ℝ => t⁻¹ * sinh (y*t)) (𝓝[≠] 0) (𝓝 y) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul y).sinh.tendsto_slope_zero)
  have h2 : Tendsto (fun t : ℝ => t⁻¹ * sinh t) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (hasDerivAt_sinh (0 : ℝ)).tendsto_slope_zero
  have h3 : Tendsto (fun t : ℝ => sinh (y*t) / sinh t) (𝓝[≠] 0) (𝓝 y) := by
    have h := h1.div h2 one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_div_mul_left _ _ (inv_ne_zero (show t ≠ 0 from ht))
  have hc : ContinuousAt (fun t : ℝ => t ^ (-d)) y :=
    continuousAt_id.rpow_const (.inl hy.ne')
  exact hc.tendsto.comp (h3.mono_left (nhdsGT_le_nhdsNE 0))

def exponent (g : ℕ → ℝ) (n : ℕ) := -log (g n) / log n

theorem unbounded {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) {a b : ℝ} (hab : a < b)
    (hs : ∃ᶠ n in atTop, exponent g n < a) :
    ∀ B : ℝ, ∃ n, B < scale g b n := by
  intro B
  have h : Tendsto (fun n : ℕ => (n : ℝ) ^ (b-a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hB, h1⟩ :=
    (hs.and_eventually ((h.eventually (eventually_gt_atTop B)).and
      (eventually_gt_atTop 1))).exists
  have hn' : 1 < (n : ℝ) := by exact_mod_cast h1
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlow : (n : ℝ) ^ (-a) < g n := by
    apply (log_lt_log_iff (by positivity) (hg _)).mp
    rw [log_rpow hn0]
    have := (div_lt_iff₀ (log_pos hn')).mp hn
    linarith
  refine ⟨n, hB.trans ?_⟩
  rw [sub_eq_add_neg, rpow_add hn0]
  exact mul_lt_mul_of_pos_left hlow (by positivity)

/-- Cylinder predictions on usable lengths and the cylinder-to-plane
comparison. The parameter t is half the scaled separation. -/
def Comparison (g : ℕ → ℝ) (d y : ℝ) (l : Filter ℕ) : Prop :=
  ∃ (F : ℝ → ℕ → ℝ) (a b : ℝ → ℝ),
    Tendsto a (𝓝[>] 0) (𝓝 1) ∧ Tendsto b (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (F t) l (𝓝 ((sinh (y*t) / sinh t)^(-d))) ∧
      ∀ᶠ n in l, a t * F t n ≤ g ⌊y*n⌋₊ / g n ∧ g ⌊y*n⌋₊ / g n ≤ b t * F t n

theorem Comparison.ratio {g : ℕ → ℝ} {d y : ℝ} {l : Filter ℕ}
    (h : Comparison g d y l) (hy : 0 < y) :
    Tendsto (fun n : ℕ => g ⌊y*n⌋₊ / g n) l (𝓝 (y^(-d))) := by
  obtain ⟨_, _, _, ha, hb, h⟩ := h
  exact two_limits (cylinder_ratio hy d) ha hb h

/-- The static test can use a logarithmic lower bound on an arbitrary
unbounded sequence. The conclusion is for every dilation and length. -/
theorem regular_variation {g : ℕ → ℝ} (hg : Antitone g) (hp : ∀ i, 0 < g i)
    {d cap : ℝ} (hd : 0 < d) (hc : d < cap)
    (hbd : IsBoundedUnder (· ≤ ·) atTop (exponent g))
    (hs : liminf (exponent g) atTop < cap)
    (h : ∀ b : ℝ, d < b → b < cap → ∀ C : ℝ, 1 ≤ C →
      ∀ y : ℝ, 0 < y → Comparison g d y (lengths g b C)) :
    ∀ y : ℝ, 0 < y →
      Tendsto (fun n : ℕ => g ⌊y*n⌋₊ / g n) atTop (𝓝 (y^(-d))) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hs
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt ha' hc)
  obtain ⟨hab, hdb⟩ := max_lt_iff.mp hb
  have hb0 := hd.trans hdb
  have hrecord := unbounded hp hab (frequently_lt_of_liminf_lt hbd.isCoboundedUnder_ge ha)
  have h1 : 1 ≤ (2 : ℝ)^b := one_le_rpow (by norm_num) hb0.le
  have hr : Tendsto (fun n => g (2*n) / g n) (lengths g b ((2 : ℝ)^b))
      (𝓝 ((2 : ℝ)^(-d))) := by
    have h2 := (h b hdb hb' _ h1 2 (by norm_num)).ratio (by norm_num)
    have he : ∀ n : ℕ, ⌊(2 : ℝ) * n⌋₊ = 2*n := fun n => by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Nat.floor_natCast]
    simp_rw [he] at h2
    exact h2
  intro y hy
  exact full_limit hg hp hb0 hrecord hdb hr
    ((h b hdb hb' _ (one_le_mul_of_one_le_of_one_le h1 h1) y hy).ratio hy)

end Quench.Sparse
