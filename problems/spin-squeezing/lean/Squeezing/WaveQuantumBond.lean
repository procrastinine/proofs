module

public import Squeezing.WaveQuantumPair
public import Squeezing.WaveQuantumField

@[expose] public section

/-!
# The cutoff error of a single spin interaction
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

def exchange (s : ℝ) (a : Bool) : Block E :=
  pair (physical s a) (physical s a) - pair (free a) (free a)

def cutPair (R : ℝ) (k : ℕ) (X : Block E) :=
  let p := pair (diag (cutoff R k)) (diag (cutoff R k))
  p*X*p

theorem cutPair_apply (R : ℝ) (k : ℕ) (X : Block E) :
    cutPair R k X = pair (diag (cutoff R k)) (diag (cutoff R k)) * X *
      pair (diag (cutoff R k)) (diag (cutoff R k)) := rfl

theorem cutPair_add (R : ℝ) (k : ℕ) (X Y : Block E) :
    cutPair R k (X+Y) = cutPair R k X + cutPair R k Y := by
  simp only [cutPair_apply,mul_add,add_mul]

theorem cutPair_sub (R : ℝ) (k : ℕ) (X Y : Block E) :
    cutPair R k (X-Y) = cutPair R k X - cutPair R k Y := by
  simp only [cutPair_apply,mul_sub,sub_mul]

theorem cutPair_scale (R : ℝ) (k : ℕ) (z : ℂ) (X : Block E) :
    cutPair R k (z • X) = z • cutPair R k X := by
  simp only [cutPair_apply,mul_smul_comm,smul_mul_assoc]

theorem cutPair_pair (R : ℝ) (k : ℕ) (A B : Mode E) :
    cutPair R k (pair A B) = pair (wrap R k A) (wrap R k B) := by
  let P : Mode E := diag (cutoff R k)
  have hl : right P * left A = left A * right P := by
    apply LinearMap.ext
    intro v
    funext i j
    change (cutoff R k j:ℂ) • A (fun h => v h j) i =
      A ((cutoff R k j:ℂ) • fun h => v h j) i
    rw [map_smul]
    rfl
  have hr : right (P*B) * left P = left P * right (P*B) := by
    apply LinearMap.ext
    intro v
    funext i
    change (P*B) ((cutoff R k i:ℂ) • v i) = (cutoff R k i:ℂ) • (P*B) (v i)
    rw [map_smul]
  change left P*right P*(left A*right B)*(left P*right P) =
    left (P*A*P)*right (P*B*P)
  rw [←mul_assoc (left P*right P),mul_assoc (left P) (right P),hl,
    ←mul_assoc (left P) (left A),mul_assoc _ (right P) (right B),←right_mul,
    ←mul_assoc _ (left P),mul_assoc _ (right (P*B)) (left P),hr,
    left_mul,left_mul,right_mul]
  simp only [mul_assoc,right_mul]

theorem exchange_cut (s R : ℝ) (k : ℕ) (a : Bool) :
    cutPair R k (exchange s a : Block E) =
      pair (wrap R k (physical s a - free a)) (wrap R k (physical s a)) +
      pair (wrap R k (free a)) (wrap R k (physical s a - free a)) := by
  rw [exchange,cutPair_sub,cutPair_pair,cutPair_pair]
  have hw : wrap R k (physical s a - free a : Mode E) =
      wrap R k (physical s a)-wrap R k (free a) := by
    simp only [wrap,mul_sub,sub_mul]
  rw [hw]
  simp only [pair,left_sub,right_sub,mul_sub,sub_mul]
  abel

theorem exchange_bound (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4) (hs : 8*R ≤ s) (a : Bool) :
    NestedOn R k (192*(R^2/s)) (cutPair R k (exchange s a : Block E)) := by
  have hp : 0 < R := by linarith
  have hm : (k:ℝ) ≤ R := by linarith
  rw [exchange_cut,←product_cost hp]
  exact (local_pair hR hk (local_error hp hm hs a) (local_physical hp hm hs a)).add
    (local_pair hR hk (local_free hp k a) (local_error hp hm hs a))

end Squeezing.WaveQuantum
