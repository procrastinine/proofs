module

public import Kpz.Profile.WaveUniformTransfer

/-!
# Flag intervals of nearly equal widths

Splitting the ordered basis into m successive intervals lets us
estimate a column by a single quotient volume, and its dual by
the complementary quotient volume. The two ranks used below are
the numbers of basis vectors before and after the interval.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n m k : ℕ}

structure Partition (n m : ℕ) extends Groups n m where
  k : ℕ
  lo : Fin m → ℕ
  hi : Fin m → ℕ
  ordered : Monotone label
  left : ∀ b i, b ≤ label i ↔ lo b ≤ i.val
  right : ∀ b i, label i ≤ b ↔ i.val < hi b
  range : ∀ b, hi b ≤ n
  length : ∀ b, hi b ≤ lo b + k
  size : 1 ≤ k
  budget : (k:ℝ)*m ≤ n + m

namespace Partition

def cut (n m a : ℕ) := (a*n + (m-1)) / m

lemma cut_le (hm : 0 < m) (a b : ℕ) : cut n m a ≤ b ↔ a*n ≤ b*m := by
  rw [cut,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hm, Nat.succ_mul]
  omega

lemma cut_bounds (hm : 0 < m) (n a : ℕ) :
    a*n ≤ cut n m a * m ∧ cut n m a * m < a*n+m := by
  exact ⟨(cut_le hm a _).mp le_rfl,
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)⟩

/-- There are m nonempty intervals. The number of columns in
any one interval is at most n/m + 1. -/
def balanced (hm : 0 < m) (hn : m ≤ n) : Partition n m := by
  let hn₀ := hm.trans_le hn
  let a : Fin n → Fin m := fun i => ⟨i.val*m/n,
    (Nat.div_lt_iff_lt_mul hn₀).mpr (by rw [mul_comm m]; exact Nat.mul_lt_mul_of_pos_right i.isLt hm)⟩
  let p : Fin m → Fin n := fun b => ⟨cut n m b.val, by
    have he := (cut_bounds hm n b.val).2
    have hh := Nat.mul_le_mul_right n b.isLt
    rw [Nat.succ_mul,mul_comm m] at hh
    exact lt_of_not_ge (fun h => (Nat.mul_le_mul_right m h).not_gt (by omega))⟩
  exact
   { label := a
     peak := p
     section_eq := by
       intro b
       apply Fin.ext
       change cut n m b.val * m / n = b.val
       obtain ⟨hl,hu⟩ := cut_bounds hm n b.val
       exact le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hn₀).mpr
         (by rw [Nat.succ_mul]; omega))) ((Nat.le_div_iff_mul_le hn₀).mpr hl)
     k := n/m+1
     lo := fun b => cut n m b.val
     hi := fun b => cut n m (b.val+1)
     ordered := fun _ _ h => Nat.div_le_div_right (Nat.mul_le_mul_right m h)
     left := by
       intro b i
       change b.val ≤ i.val * m / n ↔ _
       rw [cut_le hm, Nat.le_div_iff_mul_le hn₀]
     right := by
       intro b i
       change i.val * m / n ≤ b.val ↔ _
       rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hn₀,
         ← not_le,← not_le (a := cut n m _) (b := i.val),cut_le hm]
     range := by
       intro b
       rw [cut_le hm,mul_comm n m]
       exact Nat.mul_le_mul_right n b.isLt
     length := by
       intro b
       rw [cut_le hm, Nat.add_mul,one_mul, Nat.add_mul,Nat.add_mul,one_mul]
       have ha := (cut_bounds hm n b.val).1
       have hb := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (n/m))
       rw [Nat.succ_mul] at hb
       omega
     size := Nat.succ_pos _
     budget := by
       have h : (n/m+1)*m ≤ n+m := by
         rw [Nat.succ_mul]
         exact Nat.add_le_add_right (Nat.div_mul_le_self n m) _
       exact_mod_cast h }

variable (P : Partition n m)

lemma inside (j : Fin n) : P.lo (P.label j) ≤ j.val ∧ j.val < P.hi (P.label j) :=
  ⟨(P.left _ _).mp le_rfl,(P.right _ _).mp le_rfl⟩

end Partition

end Kpz.Profile.UniformColour.Certificate.Angular
