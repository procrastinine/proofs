module

public import Quench.Response.FourierBlock
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A uniform estimate from the equal-time row

We use the real-space row only out to one scaled unit of distance.
Summing its power bound over the pairwise differences of a block
controls the entire squared Fourier sum. Translating the central
momentum changes only phases and costs no extra factor.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex

namespace Quench

/-- A block of m consecutive sites gives the Fejér kernel times m. -/
def blockSquare (n k : ℝ) (m : ℕ) := siteSquare n k (Finset.range m) (fun j => (j:ℤ))

def rowMeasure (ν : Measure Lab) : Measure ℝ := ν.map Prod.fst

instance (ν : Measure Lab) [IsFiniteMeasure ν] : IsFiniteMeasure (rowMeasure ν) := by
  unfold rowMeasure
  infer_instance

structure RowBound (ν : Measure Lab) (n D b : ℝ) : Prop where
  scale : 0 < n
  constant : 0 ≤ D
  exponent : 0 ≤ b
  bound : ∀ j : ℤ, |(j:ℝ)| ≤ n →
    ‖labCorrelation ν ((j:ℝ)/n) 0‖ ≤ D * (n / (1+|(j:ℝ)|))^b

theorem row_coefficient (ν : Measure Lab) (n : ℝ) (j : ℤ) :
    spatialCoefficient (rowMeasure ν) n j = labCorrelation ν ((j:ℝ)/n) 0 := by
  rw [spatialCoefficient,rowMeasure,integral_map measurable_fst.aemeasurable
    (by unfold wave; fun_prop)]
  simp [labCorrelation,labWave,wave]

theorem difference_sum (F : ℝ → ℝ) (hp : ∀ x, 0 ≤ x → 0 ≤ F x) (m : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, F |(i:ℝ)-j|) ≤
      2 * m * ∑ j ∈ Finset.range m, F j := by
  let G := fun i j : ℕ => if j ≤ i then F |(i:ℝ)-j| else 0
  have hi (i : ℕ) (h : i ∈ Finset.range m) :
      ∑ j ∈ Finset.range m, G i j ≤ ∑ j ∈ Finset.range m, F j := by
    unfold G
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_injOn (fun j => i-j) ?_ ?_ (fun j hj => ?_) (fun j _ _ => hp _ ?_)
    · intro j hj k hk he
      simp only [Finset.mem_coe,Finset.mem_filter] at hj hk
      dsimp only at he
      omega
    · intro a ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) (Finset.mem_range.mp h))
    · have hj' := (Finset.mem_filter.mp hj).2
      rw [Nat.cast_sub hj',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'))]
    · positivity
  have hG : (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, G i j) ≤
      m * ∑ j ∈ Finset.range m, F j := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_range] using Finset.sum_le_sum hi
  have hb (i j : ℕ) : F |(i:ℝ)-j| ≤ G i j + G j i := by
    unfold G
    rw [abs_sub_comm (j:ℝ) i]
    split_ifs <;> linarith [hp _ (abs_nonneg ((i:ℝ)-j))]
  refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.range m) (t := Finset.range m)
    (f := fun i j => G j i)]
  linarith

variable {ν : Measure Lab} {n D b : ℝ}

theorem row_power_sum (hb : 0 ≤ b) (hu : b < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, (1+(j:ℝ))^(-b)) ≤ (m:ℝ)^(1-b) / (1-b) := by
  have hb' := sub_pos.mpr hu
  have h (x : ℝ) (hx : 0 ≤ x) :
      (1+x)^(-b) * (1-b) ≤ (x+1)^(1-b) - x^(1-b) := by
    have hp : 0 < x+1 := by positivity
    have hneg : -1 ≤ -(x+1)⁻¹ := neg_le_neg (inv_le_one_of_one_le₀ (by linarith))
    have he := rpow_one_add_le_one_add_mul_self hneg hb'.le (by linarith)
    rw [show 1 + -(x+1)⁻¹ = x / (x+1) by field_simp; ring,
      Real.div_rpow hx hp.le,div_le_iff₀ (by positivity),
      sub_eq_add_neg (1:ℝ) b,Real.rpow_one_add' hp.le (by linarith)] at he
    rw [add_comm (1:ℝ), sub_eq_add_neg (1:ℝ) b, Real.rpow_one_add' hp.le (by linarith)]
    rw [show (1 + (1 + -b) * -(x+1)⁻¹) * ((x+1)*(x+1)^(-b)) =
      (x+1)*(x+1)^(-b) - (x+1)^(-b)*(1 + -b) by field_simp; ring] at he
    linarith
  rw [le_div_iff₀ hb',Finset.sum_mul]
  have hi (i : ℕ) : (1+(i:ℝ))^(-b) * (1-b) ≤ ((i+1:ℕ):ℝ)^(1-b) - (i:ℝ)^(1-b) := by
    push_cast
    exact h _ (by positivity)
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  rw [Finset.sum_range_sub (fun j => (j:ℝ)^(1-b)),Nat.cast_zero,Real.zero_rpow hb'.ne',sub_zero]

theorem RowBound.total (h : RowBound ν n D b) [IsFiniteMeasure ν] :
    ν univ ≤ ENNReal.ofReal (D * n^b) := by
  have h0 := h.bound 0 (by simpa using h.scale.le)
  have hi : ν.real univ ≤ D * n^b := by
    simpa [labCorrelation,labWave,wave,integral_const,Real.norm_of_nonneg measureReal_nonneg]
      using h0
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ν univ)] using
    ENNReal.ofReal_le_ofReal hi

theorem RowBound.block [IsFiniteMeasure ν] (h : RowBound ν n D b) (hu : b < 1)
    {m : ℕ} (hm : 0 < m) (hr : (m:ℝ)-1 ≤ n) (k : ℝ) :
    (∫ p, blockSquare n k m p ∂(rowMeasure ν)) ≤
      (2*D/(1-b)) * (n/(m:ℝ))^b * (m:ℝ)^2 := by
  have hn := h.scale
  have hD := h.constant
  have hr' (i : ℕ) (hi : i ∈ Finset.range m) : (i:ℝ) ≤ n := by
    have hl : (i:ℝ)+1 ≤ m := by exact_mod_cast Finset.mem_range.mp hi
    linarith
  have hb (i : ℕ) (hi : i ∈ Finset.range m) (j : ℕ) (hj : j ∈ Finset.range m) :
      phasedCoefficient (rowMeasure ν) n k ((i:ℤ)-j) ≤ D * n^b * (1+|(i:ℝ)-j|)^(-b) := by
    have hd : |(((i:ℤ)-j:ℤ):ℝ)| ≤ n := by
      push_cast
      exact abs_le.mpr ⟨by linarith [hr' j hj,Nat.cast_nonneg (α := ℝ) i],
        by linarith [hr' i hi,Nat.cast_nonneg (α := ℝ) j]⟩
    refine (phasedCoefficient_le _ _ _ _).trans ?_
    rw [row_coefficient]
    refine (h.bound _ hd).trans_eq ?_
    push_cast
    rw [Real.div_rpow hn.le (by positivity), Real.rpow_neg (by positivity)]
    ring
  rw [blockSquare, siteSquare_integral]
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hb i hi)).trans ?_
  simp only [← Finset.mul_sum]
  have hf := difference_sum (fun r => (1+r)^(-b)) (fun r hr => by positivity) m
  have hs := hf.trans (mul_le_mul_of_nonneg_left (row_power_sum h.exponent hu m) (by positivity))
  refine (mul_le_mul_of_nonneg_left hs (show 0 ≤ D*n^b by positivity)).trans_eq ?_
  have hm' : 0 < (m:ℝ) := by positivity
  rw [Real.rpow_sub hm',Real.rpow_one,Real.div_rpow hn.le hm'.le]
  ring

def blockLength (n M : ℝ) := ⌈n/M⌉₊

theorem blockLength_pos (hn : 0 < n) {M : ℝ} (hM : 0 < M) : 0 < blockLength n M :=
  Nat.ceil_pos.mpr (div_pos hn hM)

theorem blockLength_lower (n M : ℝ) : n/M ≤ (blockLength n M:ℝ) := Nat.le_ceil _

theorem blockLength_upper (hn : 0 < n) {M : ℝ} (hM : 0 < M) :
    (blockLength n M:ℝ) - 1 < n/M :=
  sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_pos hn hM).le)

theorem blockLength_range (hn : 0 < n) {M : ℝ} (hM : 0 < M)
    (j : ℕ) (hj : j ∈ Finset.range (blockLength n M)) :
    M * |((j:ℤ):ℝ)| ≤ n := by
  have hi : (j:ℝ) + 1 ≤ blockLength n M := by exact_mod_cast Finset.mem_range.mp hj
  rw [Int.cast_natCast,Nat.abs_cast,mul_comm]
  exact (le_div_iff₀ hM).mp (by linarith [blockLength_upper hn hM])

theorem RowBound.block_scaled [IsFiniteMeasure ν] (h : RowBound ν n D b)
    (hu : b < 1) (k : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    (∫ p, blockSquare n k (blockLength n M) p ∂(rowMeasure ν)) ≤
      (2*D/(1-b)) * M^b * (blockLength n M:ℝ)^2 := by
  have hn := h.scale
  have hD := h.constant
  have hM' : 0 < M := zero_lt_one.trans_le hM
  have hm := blockLength_pos hn hM'
  have hm' : (0:ℝ) < blockLength n M := by positivity
  have hr := (blockLength_upper hn hM').le.trans (div_le_self hn.le hM)
  have ht : n / (blockLength n M:ℝ) ≤ M := by
    rw [div_le_iff₀ hm', mul_comm]
    exact (div_le_iff₀ hM').mp (blockLength_lower n M)
  exact (h.block hu hm hr k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht h.exponent)
      (div_nonneg (by positivity) (sub_pos.mpr hu).le)) (by positivity))

theorem RowBound.marginal [IsFiniteMeasure ν] (h : RowBound ν n D b) (hu : b < 1)
    (k : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    ν {q | |q.1-k| ≤ M} ≤ ENNReal.ofReal ((8*D/(1-b))*M^b) := by
  have hM' := zero_lt_one.trans_le hM
  have he := siteSquare_mass (μ := rowMeasure ν) (k := k) (J := fun j : ℕ => (j:ℤ)) h.scale
    (blockLength_range h.scale hM')
  rw [Finset.card_range] at he
  have hi := he.trans (h.block_scaled hu k hM)
  have hm := blockLength_pos h.scale hM'
  have hb : (rowMeasure ν).real (momentumInterval k M) ≤ 8*D/(1-b)*M^b := by
    apply (mul_le_mul_iff_left₀ (show 0 < ((blockLength n M:ℝ)/2)^2 by positivity)).mp
    exact hi.trans_eq (by ring)
  have hc := ENNReal.ofReal_le_ofReal hb
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),rowMeasure,
    Measure.map_apply measurable_fst (momentumInterval_measurable _ _)] at hc
  exact hc

theorem row_growth {ν : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (ν i)] {N : ℕ → ℝ}
    (h : ∀ i, RowBound (ν i) (N i) D b) (hu : b < 1) :
    MarginalGrowth ν Prod.fst (8*D/(1-b)) b := by
  intro i M hM
  simpa only [sub_zero] using (h i).marginal hu 0 hM

end Quench
end
