import Kpz.YangianCorrected.LeadingCentral

/-!
# Three-line interchange for general physical representations

The two ways of moving a physical spin past two auxiliaries satisfy the
same pencil equation. Distinct rates and coefficientwise naturality suffice
to identify them by the leading trace test.
-/

noncomputable section
open Matrix Finset PowerSeries Kpz.Yangian
namespace Kpz.Yangian.Corrected.Fundamental.Braid

attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} [Fintype ι] [DecidableEq ι]


section
variable {A : Type} [Ring A] {q p : Triple A} {P : PowerSeries A}

lemma stable_of_coeff (h : ∀ n, ∀ i, Commute (coeff n P) (q i)) : Stable q P := by
  intro i
  show C (q i) * P = P * C (q i)
  ext n
  rw [coeff_C_mul,coeff_mul_C,(h _ _).eq]

lemma Stable.scale [Algebra ℂ A] (h : Stable q P) (u : ℂ) : Stable (u • q) P :=
  stable_of_coeff fun n i => (stable_coeff h n i).smul_right _

lemma Stable.add (h : Stable q P) (k : Stable p P) : Stable (q+p) P :=
  fun i => by rw [Pi.add_apply,map_add]; exact (h i).add_left (k i)

lemma Stable.neg (h : Stable q P) : Stable (-q) P :=
  fun i => by rw [Pi.neg_apply,map_neg]; exact (h i).neg_left

lemma stable_zero (P : PowerSeries A) : Stable 0 P :=
  fun i => by rw [Pi.zero_apply,map_zero]; exact Commute.zero_left _

lemma twist_add_right (q p r : Triple A) :
    twist q (p+r) = twist q p + twist q r := by
  funext i
  cases i <;> simp only [twist,Pi.add_apply,mul_add,two_mul] <;> abel
end

open scoped ComplexOrder
variable {q p r j : Triple (Mat ι)} {u v : ℂ}


variable {P Q R : PowerSeries (Mat ι)}

structure Three (q p r j : Triple (Mat ι)) (u v : ℂ)
    (P Q R : PowerSeries (Mat ι)) : Prop where
  pair : Sends (q+p) (rate q p u v) (twist q p) (-twist q p) P
  first : Sends (q+r) (u • q) (j+twist q r) (j-twist q r) Q
  second : Sends (p+r) (v • p) (j+twist p r) (j-twist p r) R
  pair_r : Stable r P
  pair_j : Stable j P
  first_p : Stable p Q
  second_q : Stable q R
  apart : Apart p r

variable (h : Three q p r j u v P Q R)
include h

lemma Three.augment_pair :
    Sends (q+p+r) (rate q p u v) (j+mixed q p r)
      (j-(twist q p - twist q r - twist p r)) P ∧
    Sends (q+p+r) (rate q p u v) (j+(twist q p - twist q r - twist p r))
      (j-mixed q p r) P := by
  have he := h.pair.stable.twists h.pair_r
  rw [twist_add_left] at he
  have hx := h.pair.augment h.pair_r (stable_zero _) (h.pair_j.add he)
  have hy := h.pair.augment h.pair_r (stable_zero _) (h.pair_j.add he.neg)
  rw [add_zero] at hx hy
  simp only [mixed] at *
  constructor
  · convert hx using 1 <;> abel
  · convert hy using 1 <;> abel

lemma Three.augment_first :
    Sends (q+p+r) (rate q p u v) (j-(twist q p - twist q r - twist p r))
      (j-(twist q p + twist q r - twist p r)) Q ∧
    Sends (q+p+r) (rate q p u v) (j+(twist q p + twist q r - twist p r))
      (j+(twist q p - twist q r - twist p r)) Q := by
  have he := h.first.stable.twists h.first_p
  rw [twist_add_left,flip_twist h.apart.symm] at he
  have hx := h.first.augment h.first_p (h.first_p.scale v) he.neg
  have hy := h.first.augment h.first_p (h.first_p.scale v) he
  rw [show rate q p u v = u • q + v • p from rfl]
  constructor
  · convert hx using 1 <;> abel
  · convert hy using 1 <;> abel

lemma Three.augment_second :
    Sends (q+p+r) (rate q p u v) (j-(twist q p + twist q r - twist p r))
      (j-mixed q p r) R ∧
    Sends (q+p+r) (rate q p u v) (j+mixed q p r)
      (j+(twist q p + twist q r - twist p r)) R := by
  have he := h.second_q.twists h.second.stable
  rw [twist_add_right] at he
  have hx := h.second.augment h.second_q (h.second_q.scale u) he.neg
  have hy := h.second.augment h.second_q (h.second_q.scale u) he
  rw [show rate q p u v = u • q + v • p from rfl]
  simp only [mixed]
  constructor
  · convert hx using 1 <;> abel
  · convert hy using 1 <;> abel

theorem Three.braid (hd : Distinct q p j u v) (hc : Compact r j)
    (hn : ∀ D, Central q p r j D → Commute (C D) P ∧ Commute (C D) R) :
    P*Q*R = R*Q*P :=
  hd.equality hc ((h.augment_pair.1.join h.augment_first.1).join h.augment_second.1)
    ((h.augment_second.2.join h.augment_first.2).join h.augment_pair.2)
    h.pair.unit hn

end Kpz.Yangian.Corrected.Fundamental.Braid
