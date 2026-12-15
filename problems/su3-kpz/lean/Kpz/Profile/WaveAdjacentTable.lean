module

public import Kpz.Profile.WaveReferenceValues

/-!
# Checking the endpoint inequalities for adjacent intervals

Widths have denominator 10000. We use denominator 20000 for the height
samples so that every midpoint also has an integer index. Throughout
this calculation the ordinates have denominator 10^18. We allow an error
of 10^-9 on either side of the polynomial at each sampled argument.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Adjacent

open UniformColour.Certificate.Reference

def point (k : ℕ) : ℝ := k / 20000

def ceiling : ℝ := 0.245727

namespace Grid

def knots : List ℕ :=
  [5541,7048,7668,7909,8001,8037,8058,8079,8123,8238,8552,9446,12000]

def nodes : ℕ → List ℕ → List ℕ
  | a, [] => [4*a]
  | a, b::bs => 4*a :: (a+b-2) :: (a+b) :: (a+b+2) :: nodes b bs

def floorValue (k : ℕ) : ℕ :=
  let r := (3*20000)^2
  (numerator (k^2) r kpz / (r^kpz.length:ℕ)).toNat

def lower (k : ℕ) : ℤ := floorValue k - (10:ℤ)^9
def upper (k : ℕ) : ℤ := floorValue k + 1 + (10:ℤ)^9

/-- The integer corresponding to twice the width times the ceiling. -/
def price (k : ℕ) : ℤ := 24572700000000 * (k:ℤ)

def row (a b : ℕ) : Prop :=
  a < b ∧ 2 ≤ a+b ∧
  upper (4*a) + upper 0 - 2*lower (a+b) - price (2*a) ≤
    ((b:ℤ)-a) * (lower (a+b) - upper (a+b+2)) ∧
  upper (4*b) + upper 0 - 2*lower (a+b) - price (2*b) ≤
    ((b:ℤ)-a) * (lower (a+b) - upper (a+b-2))

instance (a b : ℕ) : Decidable (row a b) := by unfold row; infer_instance

def checked : ℕ → List ℕ → Bool
  | a, [] => decide (a = 12000)
  | a, b::bs => decide (row a b) && checked b bs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem table : checked 2335 knots = true := by decide +kernel

theorem initial : upper (4*2335) - lower 0 ≤ price (2*2335) := by decide +kernel

theorem finalBound : upper 0 ≤ 576000000000000000 := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem values :
    (0 :: nodes 2335 knots).all (fun i => check kpz i 20000 (floorValue i)) = true := by
  decide +kernel

theorem range (k : ℕ) (hk : k ∈ 0 :: nodes 2335 knots) : point k ∈ Icc (0:ℝ) 2.4 := by
  have h : (0 :: nodes 2335 knots).all (fun i => decide (i ≤ 48000)) = true := by
    decide +kernel
  have hu : k ≤ 48000 := of_decide_eq_true (List.all_eq_true.mp h k hk)
  unfold point
  exact ⟨by positivity, by linarith only [show (k:ℝ) ≤ 48000 by exact_mod_cast hu]⟩

theorem enclose {B : ℝ → ℝ} {k : ℕ} (hk : k ∈ 0 :: nodes 2335 knots)
    (h : |B (point k) - value kpz (point k)| ≤ 1/10^9) :
    (lower k:ℝ) ≤ 10^18 * B (point k) ∧ 10^18 * B (point k) ≤ (upper k:ℝ) := by
  have he := enclosure (p := kpz) (u := k) (v := 20000) (m := floorValue k)
    (by norm_num) (List.all_eq_true.mp values k hk)
  norm_num only [Nat.cast_ofNat] at he
  obtain ⟨hl,hu⟩ := abs_le.mp h
  unfold point at hl hu ⊢
  unfold lower upper
  push_cast
  constructor <;> linarith only [he.1,he.2,hl,hu]

end Grid

/-- The approximation is required only at the indicated finite set of nodes. -/
def Calibrated (B : ℝ → ℝ) : Prop :=
  ∀ k ∈ 0 :: Grid.nodes 2335 Grid.knots, |B (point k) - value kpz (point k)| ≤ 1/10^9

theorem Calibrated.of_uniform {B : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0:ℝ) 2.4, |B x - value kpz x| ≤ 1/10^9) : Calibrated B :=
  fun k hk => h _ (Grid.range k hk)

end Kpz.Profile.Adjacent
