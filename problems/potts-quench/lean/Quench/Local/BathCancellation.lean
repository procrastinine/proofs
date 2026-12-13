module

public import Quench.Local.OrderedMoments

/-!
# Removing a known end of a thermal interval

In a product state the left and right variables commute across sides,
while words on either side can be fully noncommutative. From moments
of their sums and one known marginal, recover the other marginal to
the same degree.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

variable {D A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]

/-- The variables measured on the environmental space split into commuting
left and right contributions with specified marginal moments. -/
structure Split (σ : A →ₗ[ℂ] ℂ) (Z : D → A) (f g : List D → ℂ) where
  L : D → A
  R : D → A
  total : ∀ i, Z i = L i + R i
  sides : ∀ i j, Commute (R i) (L j)
  factor : ∀ l r, σ (gap L l * gap R r) = f l * g r

namespace Split

variable {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ}
    {Z : D → A} {W : D → B} {f g h : List D → ℂ}

def mixed (u : Split σ Z f g) (l s t : List D) : ℂ :=
  σ (gap u.L l * gap u.R s * gap Z t)

theorem commute (u : Split σ Z f g) (s : List D) (i : D) :
    Commute (gap u.R s) (u.L i) := by
  induction s with
  | nil => exact Commute.one_left _
  | cons j s ih => exact (u.sides j i).mul_left ih

theorem peel (u : Split σ Z f g) (l s : List D) (i : D) (t : List D) :
    u.mixed l s (i :: t) =
    u.mixed (l ++ [i]) s t + u.mixed l (s ++ [i]) t := by
  unfold mixed
  have hgap {X : D → A} (a : List D) : gap X (a ++ [i]) = gap X a * X i := by simp [gap]
  rw [hgap, hgap, show gap Z (i :: t) = Z i * gap Z t from rfl, u.total,
    add_mul, mul_add, map_add]
  simp only [mul_assoc]
  rw [← mul_assoc (gap u.R s) (u.L i), (u.commute s i).eq, mul_assoc]

theorem lower (u : Split σ Z f g) (v : Split τ W f h) {m : ℕ}
    (he : ∀ t : List D, t.length ≤ m → g t = h t)
    (l s t : List D) (hl : s.length + t.length ≤ m) :
    u.mixed l s t = v.mixed l s t := by
  induction t generalizing l s with
  | nil =>
    simp [mixed, show gap Z [] = 1 from rfl, show gap W [] = 1 from rfl, u.factor,
      v.factor, he s (by simpa using hl)]
  | cons i t ih =>
    rw [u.peel, v.peel, ih (l ++ [i]) s (by simp at hl; omega),
      ih l (s ++ [i]) (by simp at hl ⊢; omega)]

theorem top (u : Split σ Z f g) (v : Split τ W f h) {m : ℕ}
    (he : ∀ t : List D, t.length ≤ m → g t = h t)
    (l s t : List D) (hl : s.length + t.length ≤ m+1) :
    u.mixed l s t - v.mixed l s t = f l * (g (s ++ t) - h (s ++ t)) := by
  induction t generalizing s with
  | nil =>
    simp only [mixed, show gap Z [] = 1 from rfl, show gap W [] = 1 from rfl,
      mul_one, u.factor, v.factor, List.append_nil, mul_sub]
  | cons i t ih =>
    rw [u.peel, v.peel, u.lower v he (l ++ [i]) s t (by simp at hl; omega),
      add_sub_add_left_eq_sub, ih (s ++ [i]) (by simp at hl ⊢; omega)]
    simp

/-- Exact deconvolution through any prescribed order. -/
theorem cancel (u : Split σ Z f g) (v : Split τ W f h) (hf : f [] = 1)
    (n : ℕ) (he : ∀ l : List D, l.length ≤ n → σ (gap Z l) = τ (gap W l)) :
    ∀ l : List D, l.length ≤ n → g l = h l := by
  induction n with
  | zero =>
    intro l hl
    have hl' : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    have ht := u.factor [] []
    have hk := v.factor [] []
    have hn := he [] le_rfl
    simp [gap, hf] at ht hk hn
    exact ht.symm.trans (hn.trans hk)
  | succ n ih =>
    intro l hl
    have hm := u.top v (m := n) (ih (fun t ht => he t (Nat.le_succ_of_le ht)))
      [] [] l (by simpa using hl)
    simp only [mixed, show gap u.L [] = 1 from rfl, show gap u.R [] = 1 from rfl,
      show gap v.L [] = 1 from rfl, show gap v.R [] = 1 from rfl,
      one_mul, he l hl, sub_self, hf, List.nil_append] at hm
    exact sub_eq_zero.mp hm.symm

end Split

end Quench.LocalQuench
end
