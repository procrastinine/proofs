module

public import Quench.Potts.Torus.SquareControl
public import Quench.Potts.Torus.SquareSusceptibility
public import Quench.Three.Gibbs
public import Quench.FK.SpinThree

/-!
# Record lengths for the microscopic three-colour spin

The positive slit sum gives a lower bound of order inverse side
length. At the bulk normalization this lower bound survives because
of the precise vacuum correction. In particular the record set is
unbounded for each exponent larger than one.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral

variable {n N : ℕ} {γ ζ : ℝ} {f : Colour → ℝ}

def standard (c : Colour) := (3 / √2) * spinMark c

theorem standard_centred : ∑ c, standard c = 0 := by
  unfold standard
  rw [← Finset.mul_sum,spin_centred,mul_zero]

theorem standard_unit : spinVariance standard = 1 := by
  norm_num [spinVariance,standard,spinMark,q,δ,Colour,Fin.sum_univ_succ]
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem correction_limit :
    Tendsto (fun n : ℕ => n * log (growth Colour normalization n)) atTop (𝓝 (2*π/15)) :=
  growth_limit calibrated vacuum_limit

theorem lower_asymptotic :
    ∀ᶠ n : ℕ in atTop, 1 ≤ unmarked Colour (scale normalization) (bond ell) n n := by
  filter_upwards [correction_limit.eventually (lt_mem_nhds
    (by positivity : 0 < 2*π/15))] with n h
  refine le_trans ?_ (unmarked_lower calibrated n n)
  have ht := Real.one_lt_exp_iff.mpr h
  rw [Real.exp_nat_mul,Real.exp_log (growth_pos calibrated n)] at ht
  exact ht.le

theorem partition_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
      c ≤ unmarked Colour (scale normalization) (bond ell) n n := by
  let Z := fun n => unmarked Colour (scale normalization) (bond ell) n n
  obtain ⟨k,hk⟩ := eventually_atTop.1 lower_asymptotic
  obtain ⟨m,_,hm⟩ := exists_min_image (range (k+1)) Z ⟨0,mem_range.mpr (by omega)⟩
  have hp : 0 < Z m := (pow_pos (growth_pos calibrated m) m).trans_le
    (unmarked_lower calibrated m m)
  refine ⟨min 1 (Z m),lt_min one_pos hp, fun n _ => ?_⟩
  rcases le_total k n with hn|hn
  · exact (min_le_left _ _).trans (hk n hn)
  exact (min_le_right _ _).trans (hm n (mem_range.mpr (by omega)))

theorem bounds :
    ∃ c U : ℝ, 0 < c ∧ 0 < U ∧ ∀ (f : Colour → ℝ), (∑ i, f i) = 0 →
      spinVariance f = 1 → ∀ n : ℕ, 0 < n →
        c / n ≤ meanSpin normalization f n ∧ meanSpin normalization f n ≤ U := by
  obtain ⟨H⟩ := torus
  obtain ⟨U,hu,hU⟩ := square_bounded calibrated H
  obtain ⟨c,hc,hC⟩ := partition_lower
  refine ⟨c/10,U,by positivity,hu,fun f hf hv n hn => ?_⟩
  let : NeZero n := ⟨hn.ne'⟩
  have h₁ := susceptibility_unit n (scale_pos normalization ell_pos.le ell_upper)
    (bond_dual calibrated) (bond_pos ell_pos.le ell_upper) hf hv
  have h₂ := (lt_of_lt_of_le hc (hC n hn))
  rw [Set.mem_Icc, le_div_iff₀ h₂, div_le_one h₂] at h₁
  rw [meanSpin_eq]
  refine ⟨le_trans ?_ h₁.1,h₁.2.trans (hU n hn)⟩
  rw [div_div,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC n hn) (by positivity)

theorem unbounded (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hg : 1 < γ) :
    ∀ B : ℝ, ∃ n, B < Sparse.scale (meanSpin normalization f) γ n := by
  obtain ⟨c,_,hc,_,h⟩ := bounds
  apply Sparse.scale_unbounded hg hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_one]
  exact (h f hf hv n hn).1

theorem records (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hg : 1 < γ) :
    ∃ᶠ n in atTop, Sparse.Usable (meanSpin normalization f) γ 1 n :=
  Sparse.records (unbounded hf hv hg) le_rfl

theorem power (hz : 4*π/15 < ζ) :
    ∃ W : ℝ, 0 < W ∧ ∀ f : Colour → ℝ, Power normalization f ζ W :=
  has_power calibrated ((show 0 < 4*π/15 by positivity).trans hz).le
    (by linarith) vacuum_limit

theorem even_records (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hg : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ ∃ᶠ n in atTop,
      Even n ∧ Sparse.Usable (meanSpin normalization f) γ K n := by
  obtain ⟨W,hw,h⟩ := power (ζ := 1) (by linarith [pi_lt_d2])
  exact ⟨_,mul_pos hw (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (1+γ)),
    ((h f).growth calibrated).even hw.le (meanSpin_nonneg calibrated f)
      (by linarith) (unbounded hf hv hg)⟩

end Quench.Potts.Three.Magnetic
