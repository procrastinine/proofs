module

public import Quench.Potts.Pressure.FactorBulk
public import Quench.Potts.Pressure.SineRatio

/-!
# An explicit analytic normalization for every Potts angle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Factor

open Real

variable {l : ℝ} {z : ℂ}

theorem spacing_sum {d : ℕ → ℝ} (hd : ∀ j : ℕ, (j:ℝ)+1 ≤ d j) :
    Summable (fun j => coeff (d j)) := by
  have h : Summable (fun j : ℕ => 1 / ((j:ℝ)+1)^2) := by
    have hp (j : ℕ) : |(j:ℝ)+1| = (j:ℝ)+1 := abs_of_pos (by positivity)
    simpa only [hp,Real.rpow_two] using
      (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  refine Summable.of_nonneg_of_le (fun j => (coeff_pos (le_trans (by simp) (hd j))).le)
    (fun j => ?_) h
  have hp : 0 < d j := lt_of_lt_of_le (by positivity : 0 < (j:ℝ)+1) (hd j)
  unfold coeff
  rw [sq]
  gcongr
  · exact hd j
  · linarith [hd j]

def sineField (hl : 0 < l) (hl' : l < π/2) :=
  (Field.single (le_refl 1)).add
    ((Field.family (minus_one hl hl') (spacing_sum (spacing_le hl hl'))).add
      (Field.family (plus_one hl hl') (spacing_sum (plus_le hl hl'))))

theorem signed_norm (hz : z.re = 0) (d : ℝ) :
    ‖1 - z / (d:ℂ)‖^2 = 1 + (z.im / d)^2 := by
  simp [Complex.sq_norm,Complex.normSq_apply,hz,Complex.div_ofReal_re,Complex.div_ofReal_im]
  ring

theorem plus_norm (hz : z.re = 0) (d : ℝ) :
    ‖1 + z / (d:ℂ)‖^2 = 1 + (z.im / d)^2 := by
  simpa only [neg_div,sub_neg_eq_add,Complex.neg_im,neg_sq] using
    signed_norm (z := -z) (by simp [hz]) d

theorem product_log (hz : z.re = 0) (l : ℝ) (n : ℕ) :
    log (‖rowProduct l z n‖^2) =
    data 1 z.im + (∑ j ∈ range n, data (minus l j) z.im) +
      ∑ j ∈ range n, data (plus l j) z.im := by
  have he : ‖1-z‖^2 = 1+(z.im/1)^2 := by
    simpa using signed_norm hz 1
  have h (j : ℕ) : ‖ratio l z j‖^2 =
      (1 + (z.im/minus l j)^2)*(1 + (z.im/plus l j)^2) := by
    rw [ratio,norm_mul,mul_pow,plus_norm hz,signed_norm hz]
  rw [rowProduct,norm_mul,mul_pow,he,norm_prod,← prod_pow]
  simp_rw [h]
  rw [prod_mul_distrib,Real.log_mul (by positivity) (by positivity),Real.log_mul
    (by positivity) (by positivity),Real.log_prod (fun i _ => by positivity),
    Real.log_prod (fun i _ => by positivity),← add_assoc]
  rfl

theorem sine_boundary (hl : 0 < l) (hl' : l < π/2) : (sineField hl hl').Boundary l := by
  intro z hz
  have h₁ := Field.family_edge (minus_one hl hl') (spacing_sum (spacing_le hl hl')) hz
  have h₂ := Field.family_edge (plus_one hl hl') (spacing_sum (plus_le hl hl')) hz
  have ht := (h₁.tendsto_sum_nat.const_add (data 1 z.im)).add h₂.tendsto_sum_nat
  have hx : z ∈ Inversion.strip := by simp [Inversion.strip,hz]
  have h := ((rowProduct_limit hl hl' z).norm.pow 2).log
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (amplitude_ne hl.le hl' hx)))
  have he := tendsto_nhds_unique ht (h.congr' (Eventually.of_forall (product_log hz l)))
  rw [Real.log_pow,Nat.cast_ofNat] at he
  simp only [sineField,Field.add,Complex.add_re,Field.single,potential_edge (le_refl 1) hz]
  rw [← add_assoc]
  exact he

/-- No assumptions about harmonic extensions are needed in the speed bound. -/
def normalization (hl : 0 ≤ l) (hl' : l < π/2) : Bulk l := by
  by_cases h : l = 0
  · subst l
    exact four
  · have hp := lt_of_le_of_ne hl (Ne.symm h)
    exact (sineField hp hl').bulk hl hl' (sine_boundary hp hl')

end Quench.Potts.Factor
end
