module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Right-endpoint sums on an expanding half-line grid

For a mesh tending to zero and a cutoff tending to infinity, the
right-endpoint samples converge in integral whenever the original
function has an integrable nonincreasing envelope. This argument
does not require a bound on the total variation or a specific
relation between the mesh and the cutoff.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter MeasureTheory Set
open scoped Topology

variable {d : ℕ} {h x : ℝ} {f E : ℝ → ℝ}

def cell (h : ℝ) (j : ℕ) := Ico (j*h) (((j:ℝ)+1)*h)

def right (h : ℝ) (j : ℕ) := ((j:ℝ)+1)*h

def sample (d : ℕ) (h : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ j : Fin d, (cell h j.val).indicator (fun _ => f (right h j.val)) x

def sum (d : ℕ) (h : ℝ) (f : ℝ → ℝ) :=
  h * ∑ j : Fin d, f (right h j.val)

theorem sample_measurable (d : ℕ) (h : ℝ) (f : ℝ → ℝ) : Measurable (sample d h f) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.indicator measurableSet_Ico

theorem sample_integral (d : ℕ) (hh : 0 < h) (f : ℝ → ℝ) :
    (∫ x in Ioi (0:ℝ), sample d h f x) = sum d h f := by
  have hi (j : Fin d) : Integrable
      ((cell h j.val).indicator (fun _ => f (right h j.val))) volume := by
    rw [cell,integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rw [←integral_Ici_eq_integral_Ioi,sum,Finset.mul_sum]
  unfold sample
  rw [integral_finsetSum _ (fun j _ => (hi j).integrableOn)]
  apply Finset.sum_congr rfl
  intro j _
  have hc : cell h j.val ⊆ Ici 0 := fun _ hx =>
    le_trans (by positivity : 0 ≤ (j.val:ℝ)*h) hx.1
  rw [setIntegral_indicator (show MeasurableSet (cell h j.val) from measurableSet_Ico),inter_eq_self_of_subset_right hc,
    setIntegral_const,cell,Real.volume_real_Ico,show ((j.val:ℝ)+1)*h-j.val*h = h by ring,
    max_eq_left hh.le,smul_eq_mul]

theorem cell_iff (hh : 0 < h) (hx : 0 ≤ x) (j : ℕ) :
    x ∈ cell h j ↔ ⌊x/h⌋₊ = j := by
  rw [cell,mem_Ico,Nat.floor_eq_iff (div_nonneg hx hh.le),le_div_iff₀ hh,div_lt_iff₀ hh]

theorem sample_inside (f : ℝ → ℝ) (hh : 0 < h) (hx : 0 ≤ x) (hu : x < d*h) :
    sample d h f x = f (right h ⌊x/h⌋₊) := by
  let k : Fin d := ⟨⌊x/h⌋₊,(Nat.floor_lt (div_nonneg hx hh.le)).mpr ((div_lt_iff₀ hh).mpr hu)⟩
  rw [sample,Finset.sum_eq_single k]
  · rw [indicator_of_mem ((cell_iff hh hx _).mpr (show ⌊x/h⌋₊ = k.val from rfl))]
  · intro j _ hj
    exact indicator_of_notMem (fun hmem => hj (Fin.ext ((cell_iff hh hx j.val).mp hmem).symm)) _
  · simp

theorem sample_outside (f : ℝ → ℝ) (hh : 0 < h) (hu : d*h ≤ x) :
    sample d h f x = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  apply indicator_of_notMem
  intro hj
  have he : (j.val:ℝ)+1 ≤ d := by exact_mod_cast j.isLt
  exact (not_lt.mpr ((mul_le_mul_of_nonneg_right he hh.le).trans hu)) hj.2

theorem right_bounds (hh : 0 < h) (hx : 0 ≤ x) :
    x ≤ right h ⌊x/h⌋₊ ∧ right h ⌊x/h⌋₊ ≤ x+h := by
  have hk := (cell_iff hh hx _).mpr rfl
  refine ⟨hk.2.le,?_⟩
  rw [right,add_mul,one_mul]
  exact add_le_add_left hk.1 _

structure Envelope (f E : ℝ → ℝ) : Prop where
  continuous : ∀ x : ℝ, 0 < x → ContinuousAt f x
  bounded : ∀ x y : ℝ, 0 < x → x ≤ y → ‖f y‖ ≤ E x
  integrable : IntegrableOn E (Ioi 0)

theorem sample_bound (d : ℕ) (hh : 0 < h) (he : Envelope f E) (hx : 0 < x) :
    ‖sample d h f x‖ ≤ E x := by
  rcases lt_or_ge x (d*h) with hu|hu
  · rw [sample_inside f hh hx.le hu]
    exact he.bounded _ _ hx (right_bounds hh hx.le).1
  rw [sample_outside f hh hu,norm_zero]
  exact (norm_nonneg _).trans (he.bounded _ _ hx le_rfl)

theorem sum_limit {d : ℕ → ℕ} {h : ℕ → ℝ} (he : Envelope f E)
    (hp : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hw : Tendsto (fun n => (d n:ℝ)*h n) atTop atTop) :
    Tendsto (fun n => sum (d n) (h n) f) atTop (𝓝 (∫ x in Ioi (0:ℝ), f x)) := by
  have ht : Tendsto (fun n => ∫ x in Ioi (0:ℝ), sample (d n) (h n) f x) atTop
      (𝓝 (∫ x in Ioi (0:ℝ), f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence E ?_ ?_ he.integrable ?_
    · exact Eventually.of_forall fun n => (sample_measurable _ _ _).aestronglyMeasurable
    · filter_upwards [hp] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact sample_bound _ hn he hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hr : Tendsto (fun n => right (h n) ⌊x/h n⌋₊) atTop (𝓝 x) := by
      have hu := hh.const_add x
      rw [add_zero] at hu
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      · exact hp.mono fun _ hn => (right_bounds hn hx.le).1
      exact hp.mono fun _ hn => (right_bounds hn hx.le).2
    apply ((he.continuous x hx).tendsto.comp hr).congr'
    filter_upwards [hp,hw.eventually (eventually_gt_atTop x)] with n hn hu
    exact (sample_inside _ hn hx.le hu).symm
  exact ht.congr' (hp.mono fun n hn => sample_integral _ hn _)

end Squeezing.PairNoise.Frequency
