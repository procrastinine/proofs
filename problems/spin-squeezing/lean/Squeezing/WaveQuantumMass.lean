module

public import Squeezing.WaveQuantumForm

@[expose] public section

/-!
# Local operator bounds from finite occupation intervals
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {ψ : ℕ → E} {r n m l q : ℕ} {R D c d : ℝ}

def segment (l : ℕ) (v : ℕ → E) : PiLp 2 (fun _ : Fin l => E) :=
  WithLp.toLp 2 (fun i => v i)

def mass (l : ℕ) (v : ℕ → E) := ‖segment l v‖

omit [NormedSpace ℂ E] in
theorem mass_nonneg (l : ℕ) (v : ℕ → E) : 0 ≤ mass l v := norm_nonneg _

omit [NormedSpace ℂ E] in
theorem mass_sq (l : ℕ) (v : ℕ → E) :
    mass l v ^ 2 = ∑ i ∈ range l, ‖v i‖^2 := by
  rw [mass,PiLp.norm_sq_eq_of_L2]
  exact Fin.sum_univ_eq_sum_range (fun i => ‖v i‖^2) l

omit [NormedSpace ℂ E] in
theorem mass_mono (hl : l ≤ r) (v : ℕ → E) : mass l v ≤ mass r v := by
  rw [←sq_le_sq₀ (mass_nonneg _ _) (mass_nonneg _ _),mass_sq,mass_sq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => sq_nonneg _)

omit [NormedSpace ℂ E] in
theorem mass_add (l : ℕ) (v w : ℕ → E) :
    mass l (v+w) ≤ mass l v+mass l w := norm_add_le (segment l v) (segment l w)

theorem mass_scale (l : ℕ) (z : ℂ) (v : ℕ → E) :
    mass l (z • v) = ‖z‖*mass l v := norm_smul z (segment l v)

omit [NormedSpace ℂ E] in
theorem mass_zero (l : ℕ) : mass l (0 : ℕ → E) = 0 := by
  change ‖(0 : PiLp 2 (fun _ : Fin l => E))‖ = 0
  rw [norm_zero]

omit [NormedSpace ℂ E] in
theorem mass_empty (v : ℕ → E) : mass 0 v = 0 := by
  have h := mass_sq 0 v
  simpa using h

theorem norm_ladder (hR : 0 < R) (hl : (l:ℝ)+1 ≤ 4*R) (v : E) :
    ‖(Real.sqrt (l+1):ℂ) • v‖^2 ≤ amplitude R ^ 2*‖v‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (by positivity),amplitude_sq hR]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

theorem mass_down (hR : 0 < R) (hl : (l:ℝ)+1 ≤ 4*R) (v : ℕ → E) :
    mass l (down v) ≤ amplitude R*mass (l+1) v := by
  rw [←sq_le_sq₀ (mass_nonneg _ _) (mul_nonneg (amplitude_nonneg _) (mass_nonneg _ _)),
    mass_sq,mul_pow,mass_sq,sum_range_succ',mul_add,mul_sum]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply sum_le_sum
  intro i hi
  exact norm_ladder hR (by have hh : (i:ℝ) < l := by exact_mod_cast mem_range.mp hi
                           linarith only [hh,hl]) _

theorem mass_up (hR : 0 < R) (hl : (l:ℝ)+1 ≤ 4*R) (v : ℕ → E) :
    mass l (up v) ≤ amplitude R*mass (l+1) v := by
  cases l with
  | zero =>
    rw [mass_empty]
    exact mul_nonneg (amplitude_nonneg _) (mass_nonneg _ _)
  | succ l =>
    apply le_trans _ (mul_le_mul_of_nonneg_left (mass_mono (show l ≤ l+1+1 by omega) v)
      (amplitude_nonneg _))
    rw [←sq_le_sq₀ (mass_nonneg _ _) (mul_nonneg (amplitude_nonneg _) (mass_nonneg _ _)),
      mass_sq,mul_pow,mass_sq,sum_range_succ',mul_sum]
    simp only [up_apply,Nat.cast_add,Nat.cast_one,Nat.cast_zero,Real.sqrt_zero,
      Complex.ofReal_zero,zero_smul,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero,Nat.add_sub_cancel]
    apply sum_le_sum
    intro i hi
    have hh : (i:ℝ) < l := by exact_mod_cast mem_range.mp hi
    push_cast at hl
    exact norm_ladder hR (by linarith only [hh,hl]) _

theorem mass_weight {f : Weight} (h : Smooth R D q c f)
    (hl : (l:ℝ)+1 ≤ 4*R) (v : ℕ → E) :
    mass l (diag f v) ≤ c*mass (l+1) v := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_mono (Nat.le_succ l) v) h.positive)
  rw [←sq_le_sq₀ (mass_nonneg _ _) (mul_nonneg h.positive (mass_nonneg _ _)),mass_sq,
    mul_pow,mass_sq,mul_sum]
  apply sum_le_sum
  intro i hi
  have hh : (i:ℝ) < l := by exact_mod_cast mem_range.mp hi
  rw [diag_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (h.value (by linarith only [hh,hl])) _) (sq_nonneg _)


theorem Form.estimate (h : Form R D q n c A) (hR : 0 < R)
    (hl : (l:ℝ)+n ≤ 4*R) (v : ℕ → E) :
    mass l (A v) ≤ c*mass (l+n) v := by
  induction h generalizing l v with
  | zero => simp [mass_zero]
  | one => simp
  | basic b =>
    rw [Nat.cast_one] at hl
    cases b
    · exact mass_down hR hl v
    exact mass_up hR hl v
  | weight h =>
    rw [Nat.cast_one] at hl
    exact mass_weight h hl v
  | scale z _ ih =>
    rw [LinearMap.smul_apply,mass_scale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hl v) (norm_nonneg _)
  | add _ _ ih ig =>
    rw [LinearMap.add_apply,add_mul]
    exact (mass_add _ _ _).trans (add_le_add (ih hl v) (ig hl v))
  | @mul A B n m c d h _ ih ig =>
    rw [Nat.cast_add] at hl
    rw [mul_apply_eq_comp,mul_assoc,←Nat.add_assoc]
    exact (ih (by linarith only [hl,(Nat.cast_nonneg m : (0:ℝ) ≤ m)]) (B v)).trans
      (mul_le_mul_of_nonneg_left (ig (by push_cast; linarith only [hl]) v) h.positive)
  | @grow A n m c d h hn hc ih =>
    have hh : (n:ℝ) ≤ m := by exact_mod_cast hn
    exact (ih (by linarith only [hl,hh]) v).trans
      (mul_le_mul hc (mass_mono (Nat.add_le_add_left hn _) _) (mass_nonneg _ _)
        (h.positive.trans hc))

end Squeezing.WaveQuantum
