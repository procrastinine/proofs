module

public import Squeezing.HybridGibbs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# A high-temperature bound in the physical Gibbs state

The x-polarized products diagonalize the measured spin. In this basis their
eigenvalues have the binomial distribution under normalized trace. The Gibbs
density can increase the weight of its tails by at most the ratio of the
largest to the smallest Boltzmann factor. No joint diagonalization of the
magnetization and the Hamiltonian is used.
-/

noncomputable section
namespace Squeezing.ThermalTail
open ChainOperators HybridProduct HybridGibbs Exchange GuardHilbert Conjecture
open scoped InnerProductSpace

variable {N : ℕ}

def level (b : Config N) : ℝ := (∑ i, ThermalQuench.sgn (b i))/2

theorem bound_level (b : Config N) : |level b| ≤ (N:ℝ)/2 := by
  rw [level,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h (u : Bool) : |ThermalQuench.sgn u| = 1 := by cases u <;> norm_num [ThermalQuench.sgn]
  simp [h]

theorem binomial_mgf (N : ℕ) (s : ℝ) :
    (∑ b : Config N, Real.exp (s * level b)) ≤ (2:ℝ)^N * Real.exp (N * (s^2/8)) := by
  have ha (b : Config N) : Real.exp (s * level b) =
      ∏ i, Real.exp (s * ThermalQuench.sgn (b i)/2) := by
    rw [←Real.exp_sum, ←Finset.sum_div, ←Finset.mul_sum, level]
    ring_nf
  simp_rw [ha]
  rw [←Fintype.prod_sum (fun (_ : Fin N) (u : Bool) => Real.exp (s * ThermalQuench.sgn u/2))]
  have hpair : (∑ u : Bool, Real.exp (s * ThermalQuench.sgn u/2)) =
      2 * Real.cosh (s/2) := by
    rw [Fintype.sum_bool,Real.cosh_eq]
    simp only [ThermalQuench.sgn,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg,neg_div]
    ring
  rw [hpair,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (Real.cosh_pos _).le
  simpa only [show (s/2)^2/2 = s^2/8 by ring] using Real.cosh_le_exp_half_sq (s/2)

def tail (b : Config N) : ℝ :=
  Real.exp (-(N:ℝ)/4) * (Real.exp (level b) + Real.exp (-level b))

theorem tail_nonneg (b : Config N) : 0 ≤ tail b := by unfold tail; positivity

theorem tail_sum (N : ℕ) :
    (∑ b : Config N, tail b) ≤ (2:ℝ)^N * 2 * Real.exp (-(N:ℝ)/8) := by
  have hp := binomial_mgf N 1
  have hm := binomial_mgf N (-1)
  norm_num at hp hm
  simp only [tail,←Finset.mul_sum,Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add hp hm) (Real.exp_pos _).le).trans
  rw [show -(N:ℝ)/8 = -N/4 + N*(1/8) by ring, Real.exp_add]
  exact le_of_eq (by ring)

theorem level_sq (b : Config N) :
    level b ^ 2 ≤ (N:ℝ)^2/16 + (N:ℝ)^2/4 * tail b := by
  by_cases h : |level b| ≤ (N:ℝ)/4
  · have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    linarith [mul_nonneg (sq_nonneg (N:ℝ)) (tail_nonneg b)]
  · have he : 1 ≤ tail b := by
      have h1 : 1 ≤ Real.exp (-(N:ℝ)/4 + |level b|) :=
        Real.one_le_exp_iff.mpr (by linarith)
      rw [Real.exp_add] at h1
      apply h1.trans
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rcases le_total 0 (level b) with hb | hb
      · rw [abs_of_nonneg hb]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos hb]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hs := pow_le_pow_left₀ (abs_nonneg _) (bound_level b) 2
    rw [sq_abs] at hs
    linarith only [hs, sq_nonneg (N:ℝ),mul_le_mul_of_nonneg_left he (sq_nonneg (N:ℝ))]

theorem ket_basis (N : ℕ) :
    ∃ b : OrthonormalBasis (Config N) ℂ (Space N), ∀ i, b i = ket i := by
  classical
  have hon : Orthonormal ℂ (ket (N:=N)) := orthonormal_iff_ite.mpr ket_inner
  have hd : Fintype.card (Config N) = Module.finrank ℂ (Space N) := by
    simp [Space,finrank_euclideanSpace]
  have hsp := (basisOfOrthonormalOfCardEqFinrank hon hd).span_eq
  rw [coe_basisOfOrthonormalOfCardEqFinrank] at hsp
  exact ⟨OrthonormalBasis.mk hon hsp.ge, fun _ => by rw [OrthonormalBasis.coe_mk]⟩

def tailMean (v : Space N) : ℝ :=
  ∑ b : Config N, tail b * ‖⟪ket b, v⟫_ℂ‖^2

theorem ket_moment (v : Space N) (hv : ‖v‖=1) :
    expval ((jx N)^2) v ≤ (N:ℝ)^2/16 + (N:ℝ)^2/4 * tailMean v := by
  obtain ⟨b,hb⟩ := ket_basis N
  have hs := b.sum_sq_norm_inner_right v
  rw [hv,one_pow] at hs
  have hh : expval ((jx N)^2) v = ‖jx N v‖^2 := by
    change (⟪v,jx N (jx N v)⟫_ℂ).re = _
    rw [←jx_symmetric]
    exact (@norm_sq_eq_re_inner ℂ (Space N) _ _ _ _).symm
  rw [hh,←b.sum_sq_norm_inner_right]
  calc
    _ ≤ ∑ i, ((N:ℝ)^2/16 + (N:ℝ)^2/4 * tail i) * ‖⟪b i,v⟫_ℂ‖^2 := by
      apply Finset.sum_le_sum; intro i _
      rw [←jx_symmetric,hb,jx_eigen,inner_smul_left,Complex.conj_ofReal,norm_mul,mul_pow,
        Complex.norm_real,Real.norm_eq_abs,sq_abs]
      exact mul_le_mul_of_nonneg_right (level_sq i) (sq_nonneg _)
    _ = _ := by
      simp only [add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,hs,mul_one]
      simp only [hb,tailMean]


theorem tail_trace (b : OrthonormalBasis (Fin (2^N)) ℂ (Space N)) :
    (∑ i, tailMean (b i)) ≤ (2:ℝ)^N * 2 * Real.exp (-(N:ℝ)/8) := by
  unfold tailMean
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,b.sum_sq_norm_inner_left,ket_norm,one_pow,mul_one]
  exact tail_sum N

/-- At inverse temperature β the correction is exponentially small in N
if the spectral width times β is small compared with N. -/
theorem gibbs_tail (H : Op N) (hH : H.toLinearMap.IsSymmetric) (β : ℝ) (hβ : 0 ≤ β)
    {L U : ℝ} (h : ∀ v, ‖v‖=1 → L ≤ expval H v ∧ expval H v ≤ U) :
    gibbs H ((jx N)^2) β ≤ (N:ℝ)^2/16 +
      (N:ℝ)^2/2 * Real.exp (β*(U-L)-N/8) := by
  obtain ⟨b,E,he⟩ := eigenbasis H hH
  let : NeZero (2^N) := ⟨by positivity⟩
  let w i := Real.exp (-β*E i)
  let Z := ∑ i,w i
  have hz : 0<Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hE (i) : L ≤ E i ∧ E i ≤ U := by
    simpa only [level_expval H _ _ (b.norm_eq_one i) (he i)] using h (b i) (b.norm_eq_one i)
  have hZ : (2:ℝ)^N * Real.exp (-β*U) ≤ Z := calc
    _ = ∑ _i : Fin (2^N), Real.exp (-β*U) := by simp
    _ ≤ Z := Finset.sum_le_sum fun i _ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE i).2 (neg_nonpos.mpr hβ))
  have hT : (∑ i, w i * tailMean (b i)) ≤
      2 * Real.exp (β*(U-L)-N/8) * Z := calc
    _ ≤ ∑ i, Real.exp (-β*L) * tailMean (b i) := by
      apply Finset.sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hE i).1 (neg_nonpos.mpr hβ)))
        (Finset.sum_nonneg fun x _ => mul_nonneg (tail_nonneg x) (sq_nonneg _))
    _ ≤ Real.exp (-β*L) * ((2:ℝ)^N * 2 * Real.exp (-(N:ℝ)/8)) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_trace b) (Real.exp_pos _).le
    _ = 2 * Real.exp (β*(U-L)-N/8) * ((2:ℝ)^N*Real.exp (-β*U)) := by
      rw [show β*(U-L)-N/8 = (-β*L + -(N:ℝ)/8) + β*U by ring,
        Real.exp_add,Real.exp_add,neg_mul β U,Real.exp_neg]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  rw [gibbs_diagonal H _ β b E he]
  apply (div_le_iff₀ hz).2
  calc
    _ ≤ ∑ i, w i * ((N:ℝ)^2/16 + (N:ℝ)^2/4 * tailMean (b i)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (ket_moment _ (b.norm_eq_one i)) (Real.exp_pos _).le
    _ = Z * ((N:ℝ)^2/16) + (N:ℝ)^2/4 * ∑ i, w i * tailMean (b i) := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,
        mul_left_comm (w _) ((N:ℝ)^2/4),←Finset.mul_sum,Z]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hT (sq_nonneg (N:ℝ))]

theorem hot_x (hN : 64 ≤ N) (H : Op N) (hH : H.toLinearMap.IsSymmetric)
    {β L U : ℝ} (hβ : 0 ≤ β) (hwidth : β*(U-L) ≤ N/32)
    (h : ∀ v, ‖v‖=1 → L ≤ expval H v ∧ expval H v ≤ U) :
    gibbs H ((jx N)^2) β ≤ 3*(N:ℝ)^2/32 := by
  have hn : 64 ≤ (N:ℝ) := by exact_mod_cast hN
  have he : 16 ≤ Real.exp (-(β*(U-L)-N/8)) := by
    calc
      16 = (2:ℝ)^4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp 1]) 4
      _ = Real.exp 4 := by rw [←Real.exp_nat_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hd : Real.exp (β*(U-L)-N/8) ≤ 1/16 := by
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at he
    linarith
  linarith only [gibbs_tail H hH β hβ h, mul_le_mul_of_nonneg_left hd (sq_nonneg (N:ℝ))]

end Squeezing.ThermalTail
