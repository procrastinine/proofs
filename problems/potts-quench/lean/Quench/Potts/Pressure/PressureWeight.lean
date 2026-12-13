module

public import Quench.Potts.Pressure.VacuumPolynomial

/-!
# Comparison with the nonnegative polynomial on the middle line
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

/-- A harmonic barrier with positive normal derivative at the middle line
and quadratic growth in both vertical directions. -/
def barrier (z : ℂ) := 1 + z - z^2/2

theorem barrier_re (z : ℂ) :
    (barrier z).re = 1 + z.re + (z.im^2-z.re^2)/2 := by
  simp [barrier,sq]
  ring

def multiplier (P : Bulk l) (ε : ℝ) (z : ℂ) := ε * (barrier z).re - (P.φ z).re

def profile (Ω : Vacuum (finRotate n) C) (P : Bulk l) (ε : ℝ) (z : ℂ) :=
  Ω.line.entireValue l z * Complex.exp ((n:ℂ)*((ε:ℂ)*barrier z - P.φ z))

/-- The modulus contributed by a single factor of the vacuum polynomial. -/
def factor (P : Bulk l) (ε : ℝ) (z : ℂ) (b : Bool) : ℝ :=
  ‖cell l b z‖ * exp (multiplier P ε z)

theorem profile_norm (P : Bulk l) (ε : ℝ) (z : ℂ) :
    ‖profile Ω P ε z‖ = ‖Ω.line.entireValue l z‖ * exp (n * multiplier P ε z) := by
  simp [profile,Complex.norm_exp,multiplier]

theorem profile_analytic (P : Bulk l) (ε : ℝ) (hz : z ∈ band) :
    AnalyticAt ℂ (profile Ω P ε) z := by
  have hb : Differentiable ℂ barrier := by unfold barrier; fun_prop
  exact (Ω.line.entire_diff l).analyticAt z |>.mul
    (analyticAt_const.mul ((analyticAt_const.mul (hb.analyticAt z)).sub
      (P.analytic z hz))).cexp

theorem cell_pos (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 1/2) (b : Bool) :
    ∃ t : ℝ, 0 < t ∧ cell l b z = (t:ℂ) := by
  obtain ⟨t,ht,he⟩ := bead_pos hl hl' hz
  cases b
  · exact ⟨t,ht,by simp [cell,he]⟩
  · exact ⟨1+t,by positivity,by simp [cell,he]⟩

theorem factor_pos (P : Bulk l) (ε : ℝ) (hl : 0 ≤ l) (hl' : l < π/2) (hz : z.re = 1/2)
    (b : Bool) : 0 < factor P ε z b := by
  obtain ⟨t,ht,he⟩ := cell_pos hl hl' hz b
  rw [factor,he,Complex.norm_of_nonneg ht.le]
  positivity

theorem constant_norm (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (a : C) (hz : z.re = 1/2) :
    ‖Ω.line.entireValue l z‖ * Ω.x (fun _ => a) =
      ∑ d : Fin n → C, (∏ i, ‖cell l (decide (d i = a)) z‖) * Ω.x d := by
  have he (b : Bool) : cell l b z = (‖cell l b z‖ : ℂ) := by
    obtain ⟨t,ht,h⟩ := cell_pos hl hl' hz b
    rw [h,Complex.norm_of_nonneg ht.le]
  have hs := polynomial Ω hq hl hl' a z
  have hr : (∑ d : Fin n → C, (∏ i, cell l (decide (d i = a)) z) * (Ω.x d : ℂ)) =
      (↑(∑ d : Fin n → C, (∏ i, ‖cell l (decide (d i = a)) z‖) * Ω.x d):ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_prod,show (∏ i, cell l (decide (d i = a)) z) =
      ∏ i, (‖cell l (decide (d i = a)) z‖:ℂ) from prod_congr rfl (fun _ _ => he _)]
  rw [hr] at hs
  have hn : 0 ≤ ∑ d : Fin n → C, (∏ i, ‖cell l (decide (d i = a)) z‖) * Ω.x d :=
    sum_nonneg fun d _ => mul_nonneg (prod_nonneg (fun _ _ => norm_nonneg _)) (Ω.pos _).le
  have hv := congrArg norm hs
  rw [norm_mul,Complex.norm_of_nonneg (Ω.pos _).le,Complex.norm_of_nonneg hn] at hv
  exact hv

theorem norm_bound (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (a : C) (z : ℂ) :
    ‖Ω.line.entireValue l z‖ * Ω.x (fun _ => a) ≤
      ∑ d : Fin n → C, (∏ i, ‖cell l (decide (d i = a)) z‖) * Ω.x d := by
  have he := congrArg norm (polynomial Ω hq hl hl' a z)
  rw [norm_mul,Complex.norm_of_nonneg (Ω.pos _).le] at he
  rw [he]
  refine (norm_sum_le _ _).trans_eq ?_
  exact sum_congr rfl fun d _ => by
    rw [norm_mul,norm_prod,Complex.norm_of_nonneg (Ω.pos _).le]

theorem profile_compare (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hw : w.re = 1/2) {t : ℝ}
    (h : ∀ b : Bool, factor P ε z b ≤ exp t * factor P ε w b) :
    ‖profile Ω P ε z‖ ≤ exp (n*t) * ‖profile Ω P ε w‖ := by
  obtain ⟨a⟩ := (inferInstance : Nonempty C)
  have he (b : Bool) :
      ‖cell l b z‖ ≤ exp (t + multiplier P ε w - multiplier P ε z) * ‖cell l b w‖ := by
    rw [exp_sub,div_mul_eq_mul_div,le_div_iff₀ (exp_pos _),exp_add]
    simpa only [factor,mul_assoc,mul_left_comm,mul_comm] using h b
  have hk : ‖Ω.line.entireValue l z‖ ≤ exp (n * (t + multiplier P ε w - multiplier P ε z)) *
      ‖Ω.line.entireValue l w‖ := by
    rw [← mul_le_mul_iff_left₀ (Ω.pos (fun _ => a)),mul_assoc,constant_norm Ω hq hl hl' a hw,
      Finset.mul_sum]
    refine (norm_bound Ω hq hl hl' a z).trans (sum_le_sum fun d _ => ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Ω.pos d).le
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => he (decide (d i = a)))).trans_eq ?_
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,exp_nat_mul]
  rw [profile_norm,profile_norm]
  refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← exp_add,show (n:ℝ)*(t+multiplier P ε w-multiplier P ε z)+n*multiplier P ε z =
    n*t+n*multiplier P ε w by ring,exp_add]
  ring

end Quench.Potts.Pressure
end
