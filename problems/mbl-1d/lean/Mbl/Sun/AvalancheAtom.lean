module

public import Mbl.Sun.AvalancheEnergy

/-!
# A positive zero-frequency weight for every added spin

Fix one realization of the fields. Distant spins have time-averaged
memory close to one. For each of the finitely many remaining spins,
the overlap with the energy after removing distant field terms gives
a lower bound uniform in the volume. The same lower bound remains
valid when the volume limit is taken before the time average.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Sequence.Chain

open Matrix Mbl.Memory Avalanche Filter
open scoped Matrix.Norms.L2Operator Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (C : Chain ι)
    {ω d : ℕ → ℝ}

private lemma site_lower (hi : Summable fun n => C.increment n ω)
    (hd : ∀ j n t, 1 - C.siteCorr j n ω t ≤ d j)
    (he : Summable fun j => |ω (j+1)| * Real.sqrt (d (j+1)))
    {i m n : ℕ} (him : i ≤ m) (hmn : m ≤ n)
    (hh : (∑' j, |ω (j+m+1)| * Real.sqrt (d (j+m+1))) < |ω i|) :
    ((|ω i| - ∑' j, |ω (j+m+1)| * Real.sqrt (d (j+m+1))) /
        (Real.sqrt (hsSq ((C.run m).H (take m ω))) + (∑' j, C.increment j ω) + 1))^2 ≤
      C.sitePlateau i n ω := by
  have hs := hi.sum_le_tsum (Finset.Ico m n) fun j _ => C.increment_nonneg j ω
  have ht : (∑ j ∈ Finset.Ico m n, |ω (j+1)| * Real.sqrt (d (j+1))) ≤
      ∑' j, |ω (j+m+1)| * Real.sqrt (d (j+m+1)) := by
    rw [Finset.sum_Ico_eq_sub _ hmn]
    have ha := he.sum_add_tsum_nat_add m
    have hb := he.sum_le_tsum (Finset.range n) fun j _ => by positivity
    linarith only [ha,hb]
  have hn : 0 ≤ ∑' j, C.increment j ω := tsum_nonneg fun j => C.increment_nonneg j ω
  have hp : 0 < Real.sqrt (hsSq ((C.run m).H (take m ω))) +
      (∑' j, C.increment j ω) + 1 := by positivity
  rw [← Real.le_sqrt' (div_pos (sub_pos.mpr hh) hp), div_le_iff₀ hp, sub_le_iff_le_add]
  refine (C.site_energy_bound hd him hmn).trans (add_le_add ?_ ht)
  exact mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl hs).trans (le_add_of_nonneg_right (by norm_num))) (Real.sqrt_nonneg _)

/-- The bound for a specified spin has no dependence on the final volume. -/
theorem site_positive (hi : Summable fun n => C.increment n ω)
    (hd : ∀ j n t, 1 - C.siteCorr j n ω t ≤ d j)
    (he : Summable fun j => |ω (j+1)| * Real.sqrt (d (j+1)))
    (i : ℕ) (h0 : ω i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≥ i, c ≤ C.sitePlateau i n ω := by
  obtain ⟨m,him,hm⟩ := ((eventually_ge_atTop i).and
    ((tendsto_sum_nat_add (fun j => |ω (j+1)| * Real.sqrt (d (j+1)))).eventually
      (gt_mem_nhds (abs_pos.mpr h0)))).exists
  let b := ((|ω i| - ∑' j, |ω (j+m+1)| * Real.sqrt (d (j+m+1))) /
      (Real.sqrt (hsSq ((C.run m).H (take m ω))) + (∑' j, C.increment j ω) + 1))^2
  have hn : 0 ≤ ∑' j, C.increment j ω := tsum_nonneg fun j => C.increment_nonneg j ω
  have hp : 0 < b := sq_pos_of_pos (div_pos (sub_pos.mpr hm) (by positivity))
  obtain ⟨l,hl,hmin⟩ := (Finset.Icc i m).exists_min_image (fun n => C.sitePlateau i n ω)
    (Finset.nonempty_Icc.mpr him)
  refine ⟨min b (C.sitePlateau i l ω), lt_min hp
    (C.site_plateau_pos h0 (Finset.mem_Icc.mp hl).1), fun n hin => ?_⟩
  rcases le_total m n with h|h
  · exact (min_le_left _ _).trans (C.site_lower hi hd he him h hm)
  · exact (min_le_right _ _).trans (hmin n (Finset.mem_Icc.mpr ⟨hin,h⟩))

/-- A single positive bound simultaneously over every site and both
orders of the time and volume limits. -/
theorem all_sites_positive (hi : Summable fun n => C.increment n ω)
    (hd : ∀ j n t, 1 - C.siteCorr j n ω t ≤ d j)
    (he : Summable fun j => |ω (j+1)| * Real.sqrt (d (j+1)))
    (ht : Tendsto d atTop (𝓝 0)) (h0 : ∀ i, ω i ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ i,
      (∀ n ≥ i, c ≤ C.sitePlateau i n ω ∧
        Tendsto (Average.mean (C.siteCorr i n ω)) atTop (𝓝 (C.sitePlateau i n ω))) ∧
      VolumeLimit (fun n => C.siteCorr i n ω) (C.infiniteCorr i ω) ∧
      c ≤ Average.weight (C.infiniteCorr i ω) ∧
      Tendsto (Average.mean (C.infiniteCorr i ω)) atTop
        (𝓝 (Average.weight (C.infiniteCorr i ω))) := by
  choose b hb hs using fun i => C.site_positive hi hd he i (h0 i)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨l,_,hmin⟩ := (Finset.range (m+1)).exists_min_image b
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  let c := min (b l) (1/2)
  have hp : 0 < c := lt_min (hb _) (by norm_num)
  have hu (i n : ℕ) (hin : i ≤ n) : c ≤ C.sitePlateau i n ω := by
    rcases le_total i m with h|h
    · exact (min_le_left _ _).trans ((hmin i (Finset.mem_range.mpr (by omega))).trans (hs i n hin))
    have ha : d i < 1/2 := hm i h
    have hn : 1 - C.sitePlateau i n ω ≤ d i :=
      plateau_of_deficit ((C.run n).herm _) (siteSign_hermitian i n) (hd i n)
    exact (min_le_right _ _).trans (by linarith only [ha,hn])
  exact ⟨c, hp, fun i => ⟨fun n hn => ⟨hu i n hn, C.site_time_average i n ω⟩,
    C.site_volume hi i, C.site_inheritance hi i hp.le (hu i)⟩⟩

end Mbl.Sun.Sequence.Chain

namespace Mbl.Sun.Avalanche.Process.Controls

open Matrix Sequence Mbl.Memory MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology

variable {Ω : Type*} [MeasurableSpace Ω] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {P : Process Ω ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ} {ρ g α : ℝ}

private lemma repeat_shells (hs : 0 < s) {f : ℕ → ℝ} (hn : ∀ j, 0 ≤ f j)
    (hf : Summable f) : Summable (fun i => f (i/s)) := by
  refine summable_of_sum_range_le (c := (s:ℝ) * ∑' i, f i) (fun j => hn _) fun n => ?_
  have hm := Finset.range_mono (Nat.le_mul_of_pos_left n hs)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hm (fun j _ _ => hn _)).trans ?_
  rw [full_shells hs f]
  exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun j _ => hn j) (by positivity)

/-- For almost every sample with bounded fields, every added spin has
a common positive lower bound on its infinite-time memory in every
finite extension and in the thermodynamic limit. -/
theorem atom (h : P.Controls μ (fun _ => ρ) (strength s g α))
    (hs : 0 < s) (hg : 0 < g) (ha : 0 < α) (hq : ratio s α < 1)
    (hu : ∀ᵐ x ∂μ, ∃ L : ℝ, ∀ j, |P.field x j| ≤ L) :
    ∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ i,
      (∀ n ≥ i, c ≤ (P.chain x).sitePlateau i n (P.field x) ∧
        Tendsto (Average.mean ((P.chain x).siteCorr i n (P.field x))) atTop
          (𝓝 ((P.chain x).sitePlateau i n (P.field x)))) ∧
      VolumeLimit (fun n => (P.chain x).siteCorr i n (P.field x))
        ((P.chain x).infiniteCorr i (P.field x)) ∧
      c ≤ Average.weight ((P.chain x).infiniteCorr i (P.field x)) ∧
      Tendsto (Average.mean ((P.chain x).infiniteCorr i (P.field x))) atTop
        (𝓝 (Average.weight ((P.chain x).infiniteCorr i (P.field x)))) := by
  filter_upwards [hu, h.field_ne_zero, h.shells_summable le_rfl hs hg ha hq,
    h.summable_interaction hs hg ha ((ratio_ge s ha.le).trans_lt hq)] with x hb h0 hd hi
  obtain ⟨L,hL⟩ := hb
  let d (i : ℕ) := P.loss (s*(i/s)) x
  have hn (i : ℕ) : 0 ≤ d i := (P.loss_mem _ x).1
  have hsum : Summable (fun i => Real.sqrt (d i)) :=
    repeat_shells hs (fun _ => Real.sqrt_nonneg _) hd
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa only [Real.sq_sqrt (hn _), zero_pow (by norm_num : (2:ℕ) ≠ 0)] using
      hsum.tendsto_atTop_zero.pow 2
  have he : Summable (fun j => |P.field x (j+1)| * Real.sqrt (d (j+1))) :=
    Summable.of_nonneg_of_le (fun j => by positivity)
      (fun j => mul_le_mul_of_nonneg_right (hL (j+1)) (Real.sqrt_nonneg _))
      (((summable_nat_add_iff 1).mpr hsum).mul_left L)
  apply (P.chain x).all_sites_positive hi _ he ht h0
  intro j n t
  exact (P.chain x).site_deficit (P.field x)
    (show s*(j/s) ≤ j by rw [Nat.mul_comm]; exact Nat.div_mul_le_self j s) n t

end Mbl.Sun.Avalanche.Process.Controls
