import Kpz.ThermalTransport.Squares

/-!
# A test with a marked renewal

On the event of a short mark we replace the second operand by a
matrix depending on that mark. A bound in the original free Gibbs
norm is enough for each replacement, since the weighted conditional
square is a summand of the free square. For long marks it suffices
to bound the original operand in operator norm.
-/

noncomputable section
open Matrix Finset Real Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Renewal
open Auxiliary

variable {d l r n k : ℕ} [NeZero d] {η : Bond d} {β z K M δ : ℝ}

def density (η : Bond d) (β : ℝ) (l r n : ℕ) (m : Mark) :=
  (Mark.ambient η β l r m).atLength n

theorem density_state (η : Bond d) (β : ℝ) (he : l+r+2 = n)
    {m : Mark} (hm : m ∈ fitting l r) :
    0 ≤ density η β l r n m ∧ ntr (density η β l r n m) = 1 := by
  obtain ⟨hl,hr⟩ := (fit_iff _ _ _).mp hm
  exact segment_state _ ((Mark.ambient_length η β hl hr).trans he)

variable (S : Scale (Z η β))

theorem mark_state (he : l+r+2 = n) :
    freeState η β n =
      ∑ m ∈ fitting l r, chance (law η β S) l r m • density η β l r n m := by
  subst n
  have h₁ := (law η β S).upos (l+r+2)
  apply (smul_right_injective _ (Complex.ofReal_ne_zero.mpr h₁.ne'))
  dsimp only
  rw [free_mark_state η β S, Finset.smul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [← Complex.coe_smul,chance_eq _ _ _ _ hm,smul_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr h₁.ne')]
  rfl

theorem mark_moment (he : l+r+2 = n) (X : Obs d n) :
    ∑ m ∈ fitting l r, chance (law η β S) l r m * moment X (density η β l r n m) =
      (freeNorm η β X)^2 := by
  rw [← moment_free,mark_state S he,map_sum]
  simp only [map_smul,smul_eq_mul]

theorem mark_term (he : l+r+2 = n) (X : Obs d n) {m : Mark} (hm : m ∈ fitting l r) :
    chance (law η β S) l r m * moment X (density η β l r n m) ≤ (freeNorm η β X)^2 := by
  rw [← mark_moment S he]
  exact single_le_sum (f := fun m =>
    chance (law η β S) l r m * moment X (density η β l r n m))
    (fun m hm => mul_nonneg (chance_pos _ _ _ _).le
      (moment_nonneg _ (density_state η β he hm).1)) hm

theorem mark_product (he : l+r+2 = n) (X Y : Obs d n) :
    gibbs (η.HZ 0 n) β (Xᴴ * Y) =
      ∑ m ∈ fitting l r, (chance (law η β S) l r m:ℂ) *
        ntr (density η β l r n m * (Xᴴ * Y)) := by
  rw [← freeState_eval,mark_state S he,Finset.sum_mul,ntr_sum]
  exact sum_congr rfl fun m _ => by rw [← Complex.coe_smul,Matrix.smul_mul,ntr_smul]

theorem short_term (he : l+r+2 = n) (X Y : Obs d n) {m : Mark} (hm : m ∈ fitting l r)
    (h : ∃ W : Obs d n, freeNorm η β W ≤ M ∧
      ntr (density η β l r n m * (Xᴴ * Y)) = ntr (density η β l r n m * (Xᴴ * W))) :
    ‖(chance (law η β S) l r m:ℂ) * ntr (density η β l r n m * (Xᴴ * Y))‖^2 ≤
      (chance (law η β S) l r m * moment X (density η β l r n m)) * M^2 := by
  obtain ⟨W,hw,e⟩ := h
  have hp := (density_state η β he hm).1
  have ha := (chance_pos (law η β S) l r m).le
  rw [e,norm_mul,Complex.norm_of_nonneg ha,mul_pow]
  refine (mul_le_mul_of_nonneg_left (state_cauchy X W hp) (sq_nonneg _)).trans ?_
  rw [sq,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left ((mark_term S he W hm).trans
    (pow_le_pow_left₀ (sqrt_nonneg _) hw 2)) (mul_nonneg ha (moment_nonneg _ hp))

theorem mark_bound (he : l+r+2 = n) (X Y : Obs d n) (hM : 0 ≤ M)
    (hz : 1 < z) (hδ : 0 ≤ δ)
    (ht : ∑ m ∈ fitting l r, chance (law η β S) l r m * z^Mark.width m ≤ z^k * δ^2)
    (h : ∀ m ∈ fitting l r, Mark.width m ≤ k →
      ∃ W : Obs d n, freeNorm η β W ≤ M ∧
        ntr (density η β l r n m * (Xᴴ * Y)) = ntr (density η β l r n m * (Xᴴ * W))) :
    ‖gibbs (η.HZ 0 n) β (Xᴴ * Y)‖ ≤
      freeNorm η β X * (2*((k:ℝ)+1)*M + δ*‖Y‖) := by
  let L := law η β S
  let a := chance L l r
  let P := density η β l r n
  let f (m : Mark) := a m * moment X (P m)
  let g (m : Mark) := (if Mark.width m ≤ k then M^2 else 0) +
    a m * z^Mark.width m * (‖Y‖^2 / z^k)
  have hz₀ := zero_lt_one.trans hz
  have hf (m) (hm : m ∈ fitting l r) : 0 ≤ f m :=
    mul_nonneg (chance_pos _ _ _ _).le (moment_nonneg _ (density_state η β he hm).1)
  have ha (m) : 0 ≤ a m := (chance_pos _ _ _ _).le
  have hg (m) (_ : m ∈ fitting l r) : 0 ≤ g m := by
    have := ha m
    dsimp [g]
    split <;> positivity
  have ht' (m) (hm : m ∈ fitting l r) :
      ‖(a m:ℂ) * ntr (P m * (Xᴴ * Y))‖^2 ≤ f m * g m := by
    have hm' := ha m
    by_cases hk : Mark.width m ≤ k
    · refine (short_term S he X Y hm (h m hm hk)).trans (mul_le_mul_of_nonneg_left ?_ (hf m hm))
      simp only [g,ite_eq_left hk]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨hp,hn⟩ := density_state η β he hm
    rw [norm_mul,Complex.norm_of_nonneg hm',mul_pow]
    refine (mul_le_mul_of_nonneg_left (state_cauchy X Y hp) (sq_nonneg _)).trans ?_
    rw [sq,mul_mul_mul_comm]
    simp only [g,ite_eq_right hk,zero_add]
    refine mul_le_mul_of_nonneg_left ?_ (hf m hm)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((moment_le _ hp hn).trans
      ((mul_div_cancel₀ _ (pow_pos hz₀ k).ne').symm.trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz.le (by omega)) (by positivity)))) hm'
  have hg' : ∑ m ∈ fitting l r, g m ≤ (2*((k:ℝ)+1)*M + δ*‖Y‖)^2 := by
    simp only [g,sum_add_distrib,← Finset.sum_mul,← Finset.sum_filter,sum_const,nsmul_eq_mul]
    have hh : (((fitting l r).filter fun m => Mark.width m ≤ k).card:ℝ) ≤ 2*((k:ℝ)+1)^2 :=
      by exact_mod_cast few_marks l r k
    refine (add_le_add (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ht (by positivity))).trans ?_
    rw [show z^k*δ^2 * (‖Y‖^2/z^k) = (δ*‖Y‖)^2 by field_simp]
    nlinarith [mul_nonneg (show 0 ≤ 2*((k:ℝ)+1)*M by positivity)
      (show 0 ≤ δ*‖Y‖ by positivity),sq_nonneg (((k:ℝ)+1)*M)]
  rw [mark_product S he]
  apply le_of_sq_le_sq _ (mul_nonneg (show 0 ≤ freeNorm η β X from sqrt_nonneg _) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    ((sum_sq_le_sum_mul_sum_of_sq_le_mul _ hf hg ht').trans ?_)
  rw [mul_pow,← mark_moment S he]
  exact mul_le_mul_of_nonneg_left hg' (sum_nonneg hf)

end Kpz.ThermalTransport.Renewal
