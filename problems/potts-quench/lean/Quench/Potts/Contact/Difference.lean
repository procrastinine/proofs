module

public import Quench.Potts.Contact.Sign

/-!
# A monotone difference on a geometric sequence of rectangles
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

/-- F n and G n compare a circumference indexed by n with the next
one and the next but one. Symmetry identifies the reversed comparisons
with the same functions at n−1 and n−2. -/
structure Sequence (F G : ℤ → ℝ) : Prop where
  pos : ∀ n, 0 ≤ F n
  nonneg : ∀ n, 0 ≤ G n
  four : ∀ b, Range b → ∀ n : ℤ,
    0 ≤ test b (F n) (F (n-1)) (G n) (G (n-2))
  backwards : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, G (-m) ≤ C*(5/4)^m

def difference (F G : ℤ → ℝ) (b : ℝ) (n : ℤ) :=
  b*F n - 0.44*(b^2*G n+G (n-1))

variable {F G : ℤ → ℝ}

theorem Range.pos (hb : Range b) : 0 < b := lt_of_lt_of_le (by norm_num) hb.1

theorem Range.top : Range 1.12 := ⟨by norm_num,le_rfl⟩
theorem Range.bottom : Range 1.105 := ⟨le_rfl,by norm_num⟩

namespace Sequence

variable (h : Sequence F G)
include h

theorem upper (n : ℤ) (b : ℝ) : difference F G b n ≤ b*F n := by
  exact sub_le_self _ (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (sq_nonneg _) (h.nonneg _)) (h.nonneg _)))

theorem increment (hb : Range b) (n : ℤ) :
    difference F G b (n-1) + 0.0004*b^3*F n ≤ b^2*difference F G b n := by
  have h₁ := h.four b hb n
  rw [difference,difference,show n-1-1 = n-2 by ring]
  unfold test at h₁
  linarith only [h₁]

theorem consecutive (hb : Range b) (n : ℤ) :
    difference F G b (n-1) ≤ b^2*difference F G b n := by
  have := hb.pos
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (h.pos n))).trans
    (h.increment hb n)

theorem backward (hb : Range b) (n : ℤ) (m : ℕ) :
    difference F G b (n-m) ≤ (b^2)^m * difference F G b n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,← sub_sub,pow_succ',mul_assoc]
    exact (h.consecutive hb _).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg _))

theorem from_one (hb : Range b) (n : ℕ) :
    difference F G b 0 ≤ (b^2)^n * difference F G b n := by
  simpa only [sub_self] using h.backward hb n n

theorem bound (hb : Range b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, -(C*(5/4)^m) ≤ difference F G b (-m) := by
  obtain ⟨C,hC,hg⟩ := h.backwards
  refine ⟨0.44*(b^2+5/4)*C,by positivity,?_⟩
  intro m
  have h₁ := hg (m+1)
  rw [Nat.cast_succ,neg_add,← sub_eq_add_neg,pow_succ] at h₁
  unfold difference
  linarith only [mul_nonneg hb.pos.le (h.pos (-m)),h₁,mul_le_mul_of_nonneg_left (hg m) (sq_nonneg b)]

theorem initial (n : ℤ) : 0 ≤ difference F G 1.12 n := by
  have hh (n : ℕ) : 0 ≤ difference F G 1.12 (-n) := by
    obtain ⟨C,hC,hg⟩ := h.bound Range.top
    let R := 5/4/(1.12:ℝ)^2
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ R by unfold R; norm_num) (show R < 1 by unfold R; norm_num)).const_mul
        (-(C*(5/4)^n))
    rw [mul_zero] at ht
    apply le_of_tendsto ht
    refine .of_forall fun m => ?_
    have h₁ := hg (n+m)
    rw [Nat.cast_add,neg_add,← sub_eq_add_neg,pow_add] at h₁
    unfold R
    rw [div_pow (5/4:ℝ) (1.12^2) m,← mul_div_assoc,neg_mul,mul_assoc]
    exact (div_le_iff₀' (by positivity)).mpr (h₁.trans (h.backward Range.top (-n) m))
  rcases le_or_gt n 0 with hn|hn
  · simpa [Int.toNat_of_nonneg (neg_nonneg.mpr hn)] using hh (-n).toNat
  have h₀ : 0 ≤ difference F G 1.12 0 := by simpa using hh 0
  have h₁ := h₀.trans (h.from_one Range.top n.toNat)
  rw [Int.toNat_of_nonneg hn.le] at h₁
  exact nonneg_of_mul_nonneg_right h₁ (by positivity)

end Sequence

end Quench.Potts.Contact
end
