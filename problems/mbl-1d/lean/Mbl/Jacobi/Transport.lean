module

public import Mbl.Jacobi.ProjectionDecay
public import Mbl.Jacobi.Principal

/-!
# Propagating amplitudes through a Jacobi segment

One step in either direction costs the inverse hopping on the crossed
edge. Multiplying before iterating the recurrence gives a single
product over the traversed segment and requires no division by an
individual hopping.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Chain

variable {n i j k l r : ℕ} {A : Chain n} {M E T : ℝ} {u : ℕ → ℝ}

def leftData (A : Chain n) (u : ℕ → ℝ) (i : ℕ) :=
  |u i| + |A.t (i-1) * u (i-1)|

def rightData (A : Chain n) (u : ℕ → ℝ) (i : ℕ) :=
  |u i| + |A.t i * u (i+1)|

def transportStep (M : ℝ) := 1 + 4*M + M^2

lemma transportStep_one (hM : 0 ≤ M) : 1 ≤ transportStep M := by
  unfold transportStep
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)

private lemma move {x y z t v : ℝ} (hm : 0 ≤ M) (he : |E| ≤ 3*M)
    (hv : |v| ≤ M) (ht : |t| ≤ M) (h : E*x = v*x + y + t*z) :
    |t| * (|z| + |t*x|) ≤ transportStep M * (|x| + |y|) := by
  have hz : |t*z| ≤ 3*M * |x| + M * |x| + |y| := by
    rw [show t*z = E*x - v*x - y by linarith]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right he (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
  rw [mul_add, ← abs_mul, abs_mul t x, ← mul_assoc |t|, ← sq]
  refine (add_le_add hz (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht 2)
    (abs_nonneg _))).trans ?_
  unfold transportStep
  linarith only [abs_nonneg x, mul_nonneg hm (abs_nonneg y),
    mul_nonneg (sq_nonneg M) (abs_nonneg y)]

lemma move_right (hM : Bounded A M) (he : |E| ≤ 3*M) (hi : 1 ≤ i) (hn : i ≤ n)
    (h : E * u i = A.action u i) :
    |A.t i| * A.leftData u (i+1) ≤ transportStep M * A.leftData u i := by
  rw [leftData, Nat.add_sub_cancel]
  exact move (zero_le_one.trans hM.one) he (hM.diag _ hi hn) (hM.edge _ hn) h

lemma move_left (hM : Bounded A M) (he : |E| ≤ 3*M) (hn : i+1 ≤ n)
    (h : E * u (i+1) = A.action u (i+1)) :
    |A.t i| * A.rightData u i ≤ transportStep M * A.rightData u (i+1) := by
  unfold action at h
  rw [Nat.add_sub_cancel, add_right_comm] at h
  rw [rightData, rightData]
  exact move (zero_le_one.trans hM.one) he (hM.diag _ (by omega) hn) (hM.edge _ (by omega)) h

lemma transport_right (hM : Bounded A M) (he : |E| ≤ 3*M)
    (hi : 1 ≤ i) (hij : i ≤ j) (hn : j ≤ n)
    (h : ∀ k, i ≤ k → k < j → E * u k = A.action u k) :
    |A.segment i j| * A.leftData u j ≤ transportStep M ^ (j-i) * A.leftData u i := by
  induction j, hij using Nat.le_induction with
  | base => simp [A.segment_empty (le_refl i)]
  | succ j hij ih =>
    have hh := move_right hM he (hi.trans hij) (by omega) (h j hij (by omega))
    rw [A.segment_right hij, abs_mul, mul_assoc, Nat.succ_sub hij, pow_succ]
    refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans ?_
    rw [mul_left_comm, mul_comm (_^_), mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega) (fun k hk hk' => h k hk (by omega)))
      (zero_le_one.trans (transportStep_one (zero_le_one.trans hM.one)))

lemma transport_left (hM : Bounded A M) (he : |E| ≤ 3*M)
    (hij : i ≤ j) (hn : j ≤ n)
    (h : ∀ k, i < k → k ≤ j → E * u k = A.action u k) :
    |A.segment i j| * A.rightData u i ≤ transportStep M ^ (j-i) * A.rightData u j := by
  induction j, hij using Nat.le_induction with
  | base => simp [A.segment_empty (le_refl i)]
  | succ j hij ih =>
    have hh := move_left hM he hn (h (j+1) (by omega) le_rfl)
    rw [A.segment_right hij, abs_mul, mul_right_comm, Nat.succ_sub hij, pow_succ]
    refine (mul_le_mul_of_nonneg_right (ih (by omega)
      (fun k hk hk' => h k hk (by omega))) (abs_nonneg _)).trans ?_
    rw [mul_assoc, mul_comm (A.rightData _ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (pow_nonneg
      (zero_le_one.trans (transportStep_one (zero_le_one.trans hM.one))) _)

/-- Uniform amplification including the costs of the discarded parts
of the segment. -/
def transportCost (n : ℕ) (M T : ℝ) := T * M^n * M^n * transportStep M ^ n

lemma transportCost_nonneg (n : ℕ) (hm : 0 ≤ M) (ht : 0 ≤ T) :
    0 ≤ transportCost n M T := by
  have := transportStep_one hm
  unfold transportCost
  positivity

lemma transportCost_one (n : ℕ) (hm : 1 ≤ M) (ht : 1 ≤ T) :
    1 ≤ transportCost n M T := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ht (one_le_pow₀ hm)) (one_le_pow₀ hm))
    (one_le_pow₀ (transportStep_one (zero_le_one.trans hm)))

lemma subsegment_lower (hM : Bounded A M) (hT : 0 ≤ T) (h : 1 ≤ T * |A.segment l r|)
    (hl : l ≤ i) (hij : i ≤ j) (hr : j ≤ r) (hn : r ≤ n) :
    1 ≤ T * M^n * M^n * |A.segment i j| := by
  have hm := zero_le_one.trans hM.one
  rw [A.segment_split hl (hij.trans hr), A.segment_split hij hr, abs_mul, abs_mul] at h
  refine h.trans ?_
  rw [mul_comm |A.segment i j|, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (segment_bound hM (by omega) _) hT)
    (segment_bound hM hn _) (abs_nonneg _) (by positivity)) (abs_nonneg _)

lemma transport (hM : Bounded A M) (hT : 0 ≤ T) (h : 1 ≤ T * |A.segment l r|)
    (hl : l ≤ i) (hij : i ≤ j) (hr : j ≤ r) (hn : r ≤ n)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : |A.segment i j| * x ≤ transportStep M ^ (j-i) * y) :
    x ≤ transportCost n M T * y := by
  have hm := zero_le_one.trans hM.one
  have hh := subsegment_lower hM hT h hl hij hr hn
  have ha := le_mul_of_one_le_left hx hh
  rw [mul_assoc _ _ x] at ha
  rw [transportCost, mul_assoc _ _ y]
  exact ha.trans (mul_le_mul_of_nonneg_left (ht.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (transportStep_one hm)
      (by omega : j-i ≤ n)) hy)) (by positivity))

end Mbl.Jacobi.Chain
