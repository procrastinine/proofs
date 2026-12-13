module

public import Quench.Protocol.Shots

/-!
# Independent repetition

Sums of independent trials use product probabilities. Their
variances add, and a trial bounded by b has variance at most
the square of b. Dividing by the number of repetitions gives
the dimension-free mean square estimate for a sample average.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

namespace Menu

variable {ι : Type*} (P Q : Menu ι ℝ)

def second (i : ι) := P.expect i (fun x => x^2)
def variance (i : ι) := P.expect i (fun x => (x-P.mean i)^2)

theorem mean_eq (i : ι) : P.expect i (fun x => x) = P.mean i := rfl

theorem translated_second (i : ι) (a : ℝ) :
    P.expect i (fun x => (a+x)^2) = a^2 + (2*a)*P.mean i + P.second i := by
  have he : (fun x : ℝ => (a+x)^2) = fun x => (a^2 + 2*a*x) + x^2 := by
    funext x; ring
  rw [he,expect_add,expect_add _ _ (fun _ => a^2) (fun x => 2*a*x),expect_const,
    expect_scale _ _ (fun x : ℝ => x) (2*a),mean_eq]
  rfl

theorem variance_eq (i : ι) : P.variance i = P.second i - (P.mean i)^2 := by
  have he : (fun x : ℝ => (x-P.mean i)^2) = fun x => (-P.mean i+x)^2 := by
    funext x; ring
  rw [variance,he,translated_second]
  ring

theorem variance_nonnegative (i : ι) : 0 ≤ P.variance i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (P.nonnegative i j) (sq_nonneg _)

theorem variance_le {P : Menu ι ℝ} {b : ℝ} (h : P.Bounded b) (i : ι) :
    P.variance i ≤ b^2 := by
  rw [variance_eq]
  apply (sub_le_self _ (sq_nonneg _)).trans
  have he : P.second i ≤ P.expect i (fun _ => b^2) :=
    P.expect_mono i (fun j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _)
  exact he.trans_eq (P.expect_const i _)

def independentSum : Menu ι ℝ := P.bind fun x => Q.map fun y => x+y

theorem independentSum_mean (i : ι) :
    (P.independentSum Q).mean i = P.mean i + Q.mean i := by
  simp only [independentSum,mean,expect_bind,expect_map,id_eq]
  have he (u : ℝ) : Q.expect i (fun x => u+x) = u+Q.mean i := by
    rw [expect_add _ _ (fun _ => u) (fun x : ℝ => x),expect_const,mean_eq]
  simp only [he]
  rw [expect_add _ _ (fun x : ℝ => x) (fun _ => Q.mean i),expect_const]
  rfl

theorem independentSum_variance (i : ι) :
    (P.independentSum Q).variance i = P.variance i + Q.variance i := by
  have he : (P.independentSum Q).second i =
      P.second i + 2*Q.mean i*P.mean i + Q.second i := by
    rw [second,independentSum,expect_bind]
    simp only [expect_map,translated_second]
    have h' : (fun a : ℝ => a^2+2*a*Q.mean i+Q.second i) =
        fun a => a^2+2*Q.mean i*a+Q.second i := by funext a; ring
    rw [h',expect_add _ _ _ (fun _ => Q.second i),expect_const,
      expect_add _ _ (fun a => a^2) (fun a => 2*Q.mean i*a),
      expect_scale _ _ (fun x : ℝ => x) (2*Q.mean i),mean_eq]
    rfl
  rw [variance_eq,he,independentSum_mean,variance_eq,variance_eq]
  ring

def repeatSum : ℕ → Menu ι ℝ
  | 0 => fixed 0
  | r+1 => (repeatSum r).independentSum P

theorem repeatSum_mean (r : ℕ) (i : ι) :
    (P.repeatSum r).mean i = r * P.mean i := by
  induction r with
  | zero => simp [repeatSum,mean,expect_fixed]
  | succ r ih => rw [repeatSum,independentSum_mean,ih,Nat.cast_succ,add_mul,one_mul]

theorem repeatSum_variance (r : ℕ) (i : ι) :
    (P.repeatSum r).variance i = r * P.variance i := by
  induction r with
  | zero => simp [repeatSum,variance,mean,expect_fixed]
  | succ r ih => rw [repeatSum,independentSum_variance,ih,Nat.cast_succ,add_mul,one_mul]

def average (r : ℕ) := (P.repeatSum r).map (fun x => (r:ℝ)⁻¹ * x)

variable {r : ℕ}

theorem average_mean (hr : 0 < r) (i : ι) : (P.average r).mean i = P.mean i := by
  simp only [average,mean,expect_map,id_eq]
  rw [expect_scale _ _ (fun x : ℝ => x) (r:ℝ)⁻¹,mean_eq,repeatSum_mean,
    inv_mul_cancel_left₀ (by positivity)]
  rfl

theorem average_variance (hr : 0 < r) (i : ι) :
    (P.average r).variance i = P.variance i / r := by
  rw [variance,average_mean _ hr,average,expect_map]
  have he : (fun x : ℝ => ((r:ℝ)⁻¹*x-P.mean i)^2) =
      fun x => ((r:ℝ)⁻¹)^2 * (x-(P.repeatSum r).mean i)^2 := by
    funext x
    rw [repeatSum_mean,← mul_pow,mul_sub,inv_mul_cancel_left₀ (by positivity)]
  rw [he,expect_scale]
  change ((r:ℝ)⁻¹)^2 * (P.repeatSum r).variance i = _
  rw [repeatSum_variance]
  field_simp

theorem average_error {P : Menu ι ℝ} {b : ℝ} (h : P.Bounded b) (hr : 0 < r) (i : ι) :
    (P.average r).expect i (fun x => (x-P.mean i)^2) ≤ b^2 / r := by
  have ht := P.average_variance hr i
  rw [variance,average_mean _ hr] at ht
  rw [ht]
  exact div_le_div_of_nonneg_right (variance_le h i) (Nat.cast_nonneg _)

end Menu

end Quench.Protocol
end
