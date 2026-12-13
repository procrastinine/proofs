module

public import Mbl.Heisenberg.Rotation.Evaluation

/-!
# Telescoping over the two endpoints of a rectangle

The two endpoints of the starting collar are extended independently
up to the outer collar. On the starting edge only the other endpoint
is differenced. The sum of all backward differences is evaluation on
the outer collar, including when a collar reaches a chain boundary.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Span

open Finset

variable {b : Grid} {I J L : Span}

def panels (b : Grid) (I : Span) : Finset Span :=
  (Icc (I.outer b).lo (I.base b).lo ×ˢ Icc (I.base b).hi (I.outer b).hi).image
    fun x => ⟨x.1,x.2⟩

@[simp] lemma mem_panels :
    J ∈ panels b I ↔ (I.base b).Within J ∧ J.Within (I.outer b) := by
  rcases J with ⟨l,r⟩
  simp [panels,Within]
  omega

lemma base_outer (b : Grid) (I : Span) : (I.base b).Within (I.outer b) := by
  simp only [base,outer,Within,expand]
  omega

lemma Valid.panel (hi : I.Valid b) (h : J ∈ panels b I) : J.Valid b :=
  (hi.expand _).between (hi.expand _) (mem_panels.mp h).1 (mem_panels.mp h).2

lemma Valid.strict_base (hi : I.Valid b) (hr : I.len < b.n) : I.len < (I.base b).len := by
  simp only [Valid,len,base,Span.expand,R] at *
  omega

lemma Valid.panel_longer (hi : I.Valid b) (hr : I.len < b.n) (h : J ∈ panels b I) :
    I.len < J.len := (hi.strict_base hr).trans_le (mem_panels.mp h).1.length

lemma Valid.subset_outer (hl : L.Valid b) (hs : L.len < I.len)
    (hm : L.Meets I) : L.Within (I.outer b) := by
  simp only [Valid,len,Meets,Within,outer,Span.expand] at *
  omega

lemma Valid.active_inside (hi : I.Valid b) (h : J ∈ panels b I) : I.Within J :=
  (hi.within_expand (2*R)).trans (mem_panels.mp h).1

/-- On an edge there is just one newly added endpoint. -/
def endpoint (b : Grid) (I J : Span) := if J.lo < (I.base b).lo then J.lo else J.hi

def mode (b : Grid) (I J : Span) :=
  if J.lo < (I.base b).lo then
    if (I.base b).hi < J.hi then Mode.mixed else Mode.edge
  else if (I.base b).hi < J.hi then Mode.edge else Mode.plain

lemma plain_eq (h : J ∈ panels b I) (hp : mode b I J = Mode.plain) : J = I.base b := by
  obtain ⟨hl,hr⟩ := (mem_panels.mp h).1
  unfold mode at hp
  split_ifs at hp
  exact Span.ext (by omega) (by omega)

lemma edge_sides (hp : mode b I J = Mode.edge) :
    (J.lo < (I.base b).lo ∧ ¬(I.base b).hi < J.hi) ∨
    (¬J.lo < (I.base b).lo ∧ (I.base b).hi < J.hi) := by
  unfold mode at hp
  split_ifs at hp <;> simp_all

lemma mixed_sides (hp : mode b I J = Mode.mixed) :
    J.lo < (I.base b).lo ∧ (I.base b).hi < J.hi := by
  unfold mode at hp
  split_ifs at hp
  simp_all

def leftDiff (x : ℤ) (f : ℤ → ℝ) (l : ℤ) := if l < x then f l - f (l+1) else f l
def rightDiff (y : ℤ) (f : ℤ → ℝ) (r : ℤ) := if y < r then f r - f (r-1) else f r

private lemma sum_leftDiff (x : ℤ) (f : ℤ → ℝ) (a : ℤ) (h : a ≤ x) :
    ∑ l ∈ Icc a x, leftDiff x f l = f a := by
  rcases h.eq_or_lt with he|hl
  · subst a; simp [leftDiff]
  have he : Icc a x = insert a (Icc (a+1) x) := by
    ext i
    simp
    omega
  rw [he,sum_insert (by simp),sum_leftDiff x f (a+1) (by omega),
    leftDiff,ite_eq_left hl]
  ring
termination_by (x-a).toNat
decreasing_by omega

private lemma sum_rightDiff (y : ℤ) (f : ℤ → ℝ) (c : ℤ) (h : y ≤ c) :
    ∑ r ∈ Icc y c, rightDiff y f r = f c := by
  rcases h.eq_or_lt with he|hl
  · subst c; simp [rightDiff]
  have he : Icc y c = insert c (Icc y (c-1)) := by
    ext i
    simp
    omega
  rw [he,sum_insert (by simp),sum_rightDiff y f (c-1) (by omega),
    rightDiff,ite_eq_left hl]
  ring
termination_by (c-y).toNat
decreasing_by omega

def diff (b : Grid) (I J : Span) (f : Span → ℝ) :=
  leftDiff (I.base b).lo (fun l =>
    rightDiff (I.base b).hi (fun r => f ⟨l,r⟩) J.hi) J.lo

lemma diff_neg (b : Grid) (I J : Span) (f : Span → ℝ) :
    diff b I J (fun K => -f K) = -diff b I J f := by
  unfold diff leftDiff rightDiff
  split_ifs <;> ring

lemma telescope (b : Grid) (I : Span) (f : Span → ℝ) :
    ∑ J ∈ panels b I, diff b I J f = f (I.outer b) := by
  have h := base_outer b I
  rw [panels,sum_image,sum_product]
  · have he (l : ℤ) :
        ∑ r ∈ Icc (I.base b).hi (I.outer b).hi, diff b I ⟨l,r⟩ f =
          leftDiff (I.base b).lo (fun a => f ⟨a,(I.outer b).hi⟩) l := by
      simp only [diff,leftDiff]
      split
      · rw [sum_sub_distrib,sum_rightDiff _ _ _ h.2,sum_rightDiff _ _ _ h.2]
      · rw [sum_rightDiff _ _ _ h.2]
    simp_rw [he]
    exact sum_leftDiff _ _ _ h.1
  · rintro ⟨l,r⟩ _ ⟨a,c⟩ _ he
    simpa using he

lemma back_full (b : Grid) (I J : Span) : back b I J (false,false) = J := by
  simp [back,trim,corner]

lemma diff_plain (hp : mode b I J = Mode.plain) (f : Span → ℝ) :
    diff b I J f = f J := by
  unfold mode at hp
  split_ifs at hp
  unfold diff leftDiff rightDiff
  split_ifs
  rfl

lemma diff_edge (hp : mode b I J = Mode.edge) (f : Span → ℝ) :
    diff b I J f = f J - f (back b I J (true,true)) := by
  rcases edge_sides hp with h | h <;>
    simp [diff,leftDiff,rightDiff,back,corner,trim,h.1,h.2]

lemma diff_mixed (hp : mode b I J = Mode.mixed) (f : Span → ℝ) :
    diff b I J f = f J - f (back b I J (false,true)) -
      (f (back b I J (true,false)) - f (back b I J (true,true))) := by
  have h := mixed_sides hp
  simp [diff,leftDiff,rightDiff,back,corner,trim,h.1,h.2]

end Mbl.Heisenberg.Rotation.Span
