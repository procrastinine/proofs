module

public import Mbl.Sun.AvalancheRead

/-!
# Infinite-volume spin words

The interaction norm used to compare successive finite records is
the normalized Hilbert–Schmidt norm. Its summability gives the volume
limit locally uniformly in time. The probability of at least one
mismatch is monotone in the length of the measured word.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Avalanche

open Matrix Sequence MeasureTheory Filter Mbl.Memory
open scoped Matrix.Norms.L2Operator Topology

/-- A volume limit of time-dependent quantities, uniform on each
bounded time interval. -/
structure VolumeLimit (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) : Prop where
  at_time : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t))
  uniform : ∀ T, TendstoUniformlyOn f g atTop (Set.Icc (-T) T)
  continuous : Continuous g

theorem volumeLimit_of_dist {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ} {m : ℕ}
    (hc : ∀ n, Continuous (f n)) (hs : Summable a) (hn : ∀ n, 0 ≤ a n)
    (hd : ∀ n ≥ m, ∀ t, dist (f n t) (f (n+1) t) ≤ 2 * |t| * a n) :
    VolumeLimit f (fun t => limUnder atTop fun n => f n t) := by
  let g (t : ℝ) := limUnder atTop fun n => f n t
  let d (t : ℝ) (n : ℕ) := if m ≤ n then 2 * |t| * a n else dist (f n t) (f (n+1) t)
  have he (t : ℝ) (n : ℕ) : dist (f n t) (f (n+1) t) ≤ d t n := by
    by_cases h : m ≤ n
    · simpa only [d, ite_eq_left h] using hd n h t
    · simp [d,h]
  have hi (t : ℝ) : Summable (d t) :=
    (hs.mul_left (2 * |t|)).congr_atTop ((eventually_ge_atTop m).mono fun n h =>
      by simp [d,h])
  have hp (t : ℝ) : Tendsto (fun n => f n t) atTop (𝓝 (g t)) :=
    tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <| cauchySeq_of_summable_dist <|
      Summable.of_nonneg_of_le (fun _ => dist_nonneg) (he t) (hi t)
  have hu (T : ℝ) : TendstoUniformlyOn f g atTop (Set.Icc (-T) T) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have ht := (tendsto_sum_nat_add a).const_mul (2*T)
    rw [mul_zero] at ht
    filter_upwards [eventually_ge_atTop m, ht.eventually (gt_mem_nhds hε)] with n h h'
    intro t hT
    have hb := dist_le_tsum_of_dist_le_of_tendsto (d t) (he t) (hi t) (hp t) n
    have eq : (fun k => d t (n+k)) = (fun k => 2 * |t| * a (k+n)) := by
      funext k
      rw [show d t (n+k) = _ from ite_eq_left (by omega : m ≤ n+k), Nat.add_comm n k]
    rw [eq, tsum_mul_left] at hb
    rw [dist_comm]
    exact hb.trans_lt ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_le.mpr hT) (by norm_num)) (tsum_nonneg fun _ => hn _)).trans_lt h')
  refine ⟨hp, hu, continuous_iff_continuousAt.mpr fun t => ?_⟩
  have hh := (hu (|t|+1)).continuousOn ((Eventually.of_forall fun n => (hc n).continuousOn).frequently)
  exact hh.continuousAt (Icc_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t]))

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Process Ω ι} {μ : Measure Ω} {s : ℕ} {ρ g α : ℝ}

theorem Process.Controls.summable_interaction
    (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hs : 0 < s) (hg : 0 < g) (ha : 0 < α) (h1 : α < 1) :
    ∀ᵐ x ∂μ, Summable fun j => (P.chain x).increment j (P.field x) := by
  have ht : Summable fun j => α^(j/s) :=
    summable_of_sum_range_le (fun _ => by positivity) (shell_series hs ha.le h1)
  have hu : Summable fun j => Real.sqrt (strength s g α j) := by
    refine (ht.mul_left (g*α)).congr fun j => ?_
    rw [strength, Real.sqrt_sq (by positivity), pow_succ', mul_assoc]
  exact summable_sqrt_ae (fun j x => hsSq_nonneg ((P.chain x).W j (take j (P.field x))))
    (fun j => (h.next j).finite) (fun j => (h.next j).mean) ((summable_nat_add_iff 1).mpr hu)

end Mbl.Sun.Avalanche

namespace Mbl.Sun.Sequence.Chain

open Matrix Mbl.Memory Avalanche Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
    {ω : ℕ → ℝ}

/-- First take the volume limit at fixed last measured bit m. -/
def windowChange (k m : ℕ) (ω : ℕ → ℝ) (t : ℝ) :=
  limUnder atTop fun n => C.finiteChange k m n ω t

/-- Then measure the entire exterior of the infinite chain. -/
def infiniteChange (k : ℕ) (ω : ℕ → ℝ) (t : ℝ) := ⨆ m, C.windowChange k m ω t

theorem window_limit (hi : Summable fun n => C.increment n ω) (k m : ℕ) :
    VolumeLimit (fun n => C.finiteChange k m n ω) (C.windowChange k m ω) :=
  volumeLimit_of_dist (m := m) (fun _ => continuous_changed _ _) hi
    (fun n => C.increment_nonneg n ω) (fun _ h => C.finiteChange_dist k h ω)

theorem exterior_limit (hi : Summable fun n => C.increment n ω) (k : ℕ) (t : ℝ) :
    Monotone (fun m => C.windowChange k m ω t) ∧
    Tendsto (fun m => C.windowChange k m ω t) atTop (𝓝 (C.infiniteChange k ω t)) ∧
    C.infiniteChange k ω t ∈ Set.Icc (0:ℝ) (C.wordLoss k ω) := by
  have hh (m : ℕ) := (C.window_limit hi k m).at_time t
  have hm : Monotone (fun m => C.windowChange k m ω t) :=
    fun m l h => le_of_tendsto_of_tendsto (hh m) (hh l)
      (Eventually.of_forall fun n => C.finiteChange_mono k n ω t h)
  have hb (m : ℕ) : C.windowChange k m ω t ≤ C.wordLoss k ω :=
    le_of_tendsto (hh m) (Eventually.of_forall fun n => C.finiteChange_le k m n ω t)
  have hu : BddAbove (Set.range fun m => C.windowChange k m ω t) :=
    ⟨_, by rintro _ ⟨m,rfl⟩; exact hb m⟩
  have hn : 0 ≤ C.windowChange k 0 ω t :=
    ge_of_tendsto (hh 0) (Eventually.of_forall fun n => changed_nonneg _ _ _)
  exact ⟨hm, tendsto_atTop_ciSup hm hu, hn.trans (le_ciSup hu 0), ciSup_le hb⟩

end Mbl.Sun.Sequence.Chain

namespace Mbl.Sun.Avalanche.Process.Controls

open Matrix Sequence MeasureTheory Filter Mbl.Memory
open scoped Matrix.Norms.L2Operator Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Process Ω ι} {μ : Measure Ω} {s : ℕ} {ρ g α : ℝ}

/-- The same majorant as in the finite-volume estimate applies after
the two limits, on a single event of full measure for all times and cuts. -/
theorem volume (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hs : 0 < s) (hg : 0 < g) (ha : 0 < α) (hq : ratio s α < 1) :
    ∀ᵐ x ∂μ, ∀ k,
      (∀ m, VolumeLimit (fun n => (P.chain x).finiteChange k m n (P.field x))
        ((P.chain x).windowChange k m (P.field x))) ∧
      ∀ t, Tendsto (fun m => (P.chain x).windowChange k m (P.field x) t) atTop
          (𝓝 ((P.chain x).infiniteChange k (P.field x) t)) ∧
        (P.chain x).infiniteChange k (P.field x) t ∈ Set.Icc (0:ℝ) (P.loss k x) := by
  filter_upwards [h.summable_interaction hs hg ha ((ratio_ge s ha.le).trans_lt hq)] with x hx
  exact fun k => ⟨(P.chain x).window_limit hx k, fun t => ((P.chain x).exterior_limit hx k t).2⟩

end Mbl.Sun.Avalanche.Process.Controls
