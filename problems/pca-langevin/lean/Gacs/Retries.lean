import Gacs.CA

/-!
# Waiting for runs of favorable choices

An attempt needs a run of a prescribed length. One unfavorable choice
abandons the attempt, while a completed run reduces the number still
needed. For a list of remaining lengths the price is the probability
of falling short under independent trials. The recursion also gives
the amount to allocate to an unfavorable next choice.
-/

noncomputable section
namespace Gacs.Retry

/-- A request for `k` more successes from a list of attempts. -/
structure State where
  need : ℕ
  left : List ℕ

def advance (read miss : Bool) : State → State
  | ⟨k,[]⟩ => ⟨k,[]⟩
  | ⟨k,0 :: l⟩ => ⟨k-1,l⟩
  | ⟨k,(r+1) :: l⟩ =>
      if read then if miss then ⟨k,l⟩ else ⟨k,r :: l⟩ else ⟨k,(r+1) :: l⟩

/-- `q` is the lower bound for a favorable choice. -/
def price (q : ℝ) : List ℕ → ℕ → ℝ
  | [], k => if k = 0 then 0 else 1
  | r :: l, k => q^r * price q l (k-1) + (1-q^r) * price q l k

def value (q : ℝ) (s : State) := price q s.left s.need

variable {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1)

@[simp] theorem none_needed (q : ℝ) (l : List ℕ) : price q l 0 = 0 := by
  induction l <;> simp_all [price]

include hq hu in
theorem mono (l : List ℕ) : Monotone (price q l) := by
  induction l with
  | nil =>
    intro a b hab
    by_cases h : b = 0
    · rw [show a = b by omega]
    by_cases ha : a = 0 <;> simp [price,ha,h]
  | cons r l ih =>
    intro a b hab
    rw [price,price]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.sub_le_sub_right hab 1))
      (pow_nonneg hq _)) (mul_le_mul_of_nonneg_left (ih hab)
        (sub_nonneg.mpr (pow_le_one₀ hq hu)))

include hq hu in
theorem nn (s : State) : 0 ≤ value q s :=
  (none_needed q s.left).symm.le.trans (mono hq hu s.left (Nat.zero_le _))

include hq hu in
theorem miss_worse (read : Bool) (s : State) :
    value q (advance read false s) ≤ value q (advance read true s) := by
  obtain ⟨k,_|⟨_|r,l⟩⟩ := s
  · exact le_rfl
  · exact le_rfl
  cases read
  · exact le_rfl
  change price q (r :: l) k ≤ price q l k
  rw [price]
  have h := mul_le_mul_of_nonneg_left
    (mono hq hu l (Nat.sub_le k 1)) (pow_nonneg hq r)
  linarith

theorem split (q : ℝ) (read : Bool) (s : State) :
    value q (advance read false s) + (1-q) *
      (value q (advance read true s) - value q (advance read false s)) = value q s := by
  obtain ⟨k,_|⟨_|r,l⟩⟩ := s
  · simp [advance,value]
  · simp [advance,value,price]
  cases read <;> simp [advance,value,price,pow_succ]
  ring

def discount (q z : ℝ) (l : List ℕ) := (l.map (fun r => 1 - (1-z) * q^r)).prod

include hq hu in
theorem discount_nonneg {z : ℝ} (hz : 0 ≤ z) (l : List ℕ) :
    0 ≤ discount q z l := by
  induction l with
  | nil => simp [discount]
  | cons r l ih =>
    change 0 ≤ (1 - (1-z) * q^r) * discount q z l
    apply mul_nonneg _ ih
    have hr : q^r ≤ 1 := pow_le_one₀ hq hu
    nlinarith [mul_nonneg hz (pow_nonneg hq r)]

include hq hu in
/-- A lower-tail bound, including attempts of unequal lengths. -/
theorem exponential {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) (l : List ℕ) (k : ℕ) :
    z^k * price q l k ≤ z * discount q z l := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simpa [price,discount] using hz
    | succ k =>
      simp [discount,price,pow_succ]
      exact mul_le_of_le_one_left hz (pow_le_one₀ hz hz')
  | cons r l ih =>
    cases k with
    | zero =>
      rw [none_needed,mul_zero]
      exact mul_nonneg hz (discount_nonneg hq hu hz _)
    | succ k =>
      have ha := mul_le_mul_of_nonneg_left (ih k) (mul_nonneg hz (pow_nonneg hq r))
      have hb := mul_le_mul_of_nonneg_left (ih (k+1))
        (sub_nonneg.mpr (pow_le_one₀ hq hu : q^r ≤ 1))
      rw [price, Nat.succ_sub_one]
      change _ ≤ z * ((1 - (1-z) * q^r) * discount q z l)
      rw [pow_succ] at hb ⊢
      linarith

end Gacs.Retry
