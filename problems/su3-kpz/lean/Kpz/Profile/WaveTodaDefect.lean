import Kpz.Profile.WaveTodaPairing

/-!
# A dimension-dependent boundary value of the common component

Every individual row has modulus one. This cancels the linear
part of the change in the squared modulus of their normalized sum.
Consequently the first-order limits of the individual rows already
determine its first nonzero defect, with a coefficient depending on
the number of colours.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

variable {d : ℕ}

def defectCoefficient (d : ℕ) :=
  2 * ((d:ℝ)^2 - 4) / (45 * ((d:ℝ)^2 - 1))

theorem weight_square_sum (d : ℕ) :
    (∑ i : Plane d, weight i ^ 2) = d * ((d:ℝ)^2-1) * ((d:ℝ)^2+1) / 30 := by
  have h : ∀ n : ℕ, (∑ k ∈ range n, (((k:ℝ)+1) * (d-((k:ℝ)+1)))^2) =
      d^2*(n:ℝ)*(n+1)*(2*n+1)/6 - d*(n:ℝ)^2*(n+1)^2/2 +
        (n:ℝ)*(n+1)*(2*n+1)*(3*n^2+3*n-1)/30 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  unfold weight height
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (((k:ℝ)+1) * (d-((k:ℝ)+1)))^2),h]
  cases d with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one]; push_cast; ring

theorem gain_square_sum (hd : 2 ≤ d) :
    (2/(d:ℝ)) * (∑ i : Plane d, gain i ^ 2) = ((d:ℝ)^2+1)/(15*((d:ℝ)^2-1)) := by
  obtain ⟨hp,hp'⟩ := dimension_pos hd
  simp only [gain,div_pow,← Finset.sum_div,weight_square_sum]
  field_simp
  norm_num

theorem defect_pos (hd : 3 ≤ d) : 0 < defectCoefficient d := by
  have h : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp := (dimension_pos (by omega : 2 ≤ d)).2
  unfold defectCoefficient
  exact div_pos (mul_pos (by norm_num) (by nlinarith)) (by positivity)

theorem defect_strict {d e : ℕ} (hd : 2 ≤ d) (he : d < e) :
    defectCoefficient d < defectCoefficient e := by
  have hd' := dimension_pos hd
  have he' := dimension_pos (hd.trans he.le)
  have h : (d:ℝ) < e := by exact_mod_cast he
  rw [defectCoefficient,defectCoefficient,div_lt_div_iff₀
    (mul_pos (by norm_num) hd'.2) (mul_pos (by norm_num) he'.2)]
  linarith only [pow_lt_pow_left₀ h hd'.1.le (by decide : (2:ℕ) ≠ 0)]

theorem defect_two : defectCoefficient 2 = 0 := by norm_num [defectCoefficient]
theorem defect_three : defectCoefficient 3 = 1 / 36 := by norm_num [defectCoefficient]
theorem defect_four : defectCoefficient 4 = 8 / 225 := by norm_num [defectCoefficient]

def quadratic (c : Plane d → ℂ) :=
  ((2/(d:ℝ))^2 * ‖∑ i, c i‖^2 - 2/(d:ℝ) * ∑ i, ‖c i‖^2)

lemma quadratic_smul (z : ℂ) (c : Plane d → ℂ) :
    quadratic (fun i => z * c i) = ‖z‖^2 * quadratic c := by
  simp only [quadratic,← Finset.mul_sum,norm_mul,mul_pow]
  ring

lemma quadratic_continuous (d : ℕ) : Continuous (quadratic (d := d)) := by
  unfold quadratic
  fun_prop

lemma modulus_square (z : ℂ) : ‖1-z‖^2 = 1 - 2*z.re + ‖z‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im]
  ring

theorem defect_identity (c : Plane d → ℂ) (hu : ∀ i, ‖1-c i‖ = 1) :
    ‖phase 1 c‖^2 - 1 = quadratic c := by
  have h₁ (i : Plane d) : 2*(c i).re = ‖c i‖^2 := by
    have he := modulus_square (c i)
    rw [hu] at he
    linarith
  have hh : 2*(∑ i, c i).re = ∑ i, ‖c i‖^2 := by
    rw [Complex.re_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => h₁ i
  have hm : phase 1 c = 1 - ((2/(d:ℝ):ℝ):ℂ) * (∑ i, c i) := by
    rw [phase,common,smul_smul,smul_eq_mul]
    push_cast
    ring
  rw [hm,modulus_square,Complex.re_ofReal_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),quadratic,← hh]
  ring

lemma quadratic_gains (hd : 2 ≤ d) :
    quadratic (fun i : Plane d => (gain i:ℂ)) = defectCoefficient d := by
  have hn (i : Plane d) : ‖(gain i:ℂ)‖ = gain i := by
    rw [Complex.norm_real,Real.norm_of_nonneg (gain_pos i).le]
  obtain ⟨hp,hp'⟩ := dimension_pos hd
  rw [quadratic,← Complex.ofReal_sum,gain_sum hd,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  simp_rw [hn]
  rw [gain_square_sum hd,defectCoefficient]
  field_simp
  ring

/-- The normalized deviation of the squared modulus from one. -/
def defect (ε : ℝ) (c : Plane d → ℂ) :=
  (‖phase 1 c‖^2 - 1) / (2*ε)^4

lemma defect_scaled (ε : ℝ) (c : Plane d → ℂ) (hu : ∀ i, ‖1-c i‖ = 1) :
    defect ε c = quadratic (fun i => (((2*ε)^2 : ℝ):ℂ)⁻¹ * c i) := by
  rw [defect,defect_identity c hu,quadratic_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _),inv_pow,← pow_mul,div_eq_inv_mul]

/-- Any approach to the boundary with the stated individual limits
gives the same fourth-order defect. In particular the dyadic sequence
is admissible. -/
theorem defect_limit {α : Type*} {l : Filter α} {ε : α → ℝ} {c : α → Plane d → ℂ}
    (hd : 2 ≤ d) (p : ℝ) (hu : ∀ᶠ n in l, ∀ i, ‖1-c n i‖ = 1)
    (hc : ∀ i, Tendsto (fun n => (((2*ε n)^2 : ℝ):ℂ)⁻¹ * c n i) l
      (𝓝 (-Complex.I * p * (gain i:ℂ)))) :
    Tendsto (fun n => defect (ε n) (c n)) l (𝓝 (defectCoefficient d * p^2)) := by
  have ht : Tendsto (fun n i => (((2*ε n)^2 : ℝ):ℂ)⁻¹ * c n i) l
      (𝓝 fun i => -Complex.I * p * (gain i:ℂ)) := tendsto_pi_nhds.mpr hc
  have he := (quadratic_continuous d).continuousAt.tendsto.comp ht
  rw [quadratic_smul,quadratic_gains hd,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_comm] at he
  exact he.congr' (hu.mono fun n hn => (defect_scaled _ _ hn).symm)

theorem absolute_frequency {p : ℝ → ℝ} {ω : ℝ}
    (hd : 3 ≤ d) (hp : p 0 ≠ 0) (hdp : HasDerivAt p ω 0) :
    let f := fun x => defectCoefficient d * (p x)^2
    |deriv f 0| / (2 * √(defectCoefficient d * f 0)) = |ω| := by
  have hh := (hdp.pow 2).const_mul (defectCoefficient d)
  simp only [Pi.pow_apply] at hh
  dsimp only
  rw [hh.deriv,show defectCoefficient d * (defectCoefficient d * (p 0)^2) =
    (defectCoefficient d * p 0)^2 by ring,Real.sqrt_sq_eq_abs]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,abs_mul,abs_of_pos (defect_pos hd),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hx := defect_pos hd
  have hy := abs_pos.mpr hp
  field_simp

theorem defectCoefficient_limit :
    Tendsto defectCoefficient atTop (𝓝 (2/45)) := by
  have hg : Tendsto (fun d : ℕ => ((d:ℝ)^2-1)⁻¹) atTop (𝓝 0) := by
    exact (tendsto_atTop_add_const_right _ (-1:ℝ)
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have h := tendsto_const_nhds (x := (2/45:ℝ)) (f := atTop (α := ℕ)) |>.sub (hg.const_mul (2/15))
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have he := (dimension_pos hn).2
  unfold defectCoefficient
  field_simp
  ring

end Kpz.Profile.Toda
