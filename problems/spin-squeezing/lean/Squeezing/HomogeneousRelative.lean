module

public import Squeezing.HomogeneousKronecker

@[expose] public section

/-!
# Approximation up to one scalar phase

Only energy differences can affect a measurement. Integer combinations
of differences are exactly the combinations whose coefficients sum to
zero, regardless of which level is used as the reference.
-/

noncomputable section
namespace Squeezing.Homogeneous

open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {E F : ι → ℝ}

def RelativeSpans (E F : ι → ℝ) : Prop :=
  ∀ n : ι → ℤ, (∑ i, n i) = 0 → dot n E = 0 → dot n F = 0

def RelativeCompatible (E F : ι → ℝ) : Prop :=
  ∀ n : ι → ℤ, (∑ i, n i) = 0 → dot n E = 0 → phase (dot n F) = 1

def RelativeRecurs (E F : ι → ℝ) : Prop :=
  ∀ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ t w : ℝ, L < t ∧
    ∀ i, ‖phase (t*E i)-phase (w+F i)‖ < ε

def relative (E : ι → ℝ) (j : ι) (i : ι) := E i-E j

theorem Spans.relative (h : Spans E F) : RelativeSpans E F := fun n _ => h n

theorem RelativeSpans.affine (h : RelativeSpans E F) (a b : ℝ) :
    RelativeSpans E (fun i => a*F i+b) := by
  intro n h₀ hn
  have hh : dot n (fun i => a*F i+b) = a*dot n F + (∑ i, n i:ℤ)*b := by
    rw [dot,dot,Int.cast_sum,Finset.mul_sum,Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hh,h₀,h n h₀ hn]
  simp

theorem RelativeSpans.compatible (h : RelativeSpans E F) : RelativeCompatible E F := by
  intro n h₀ hn
  rw [h n h₀ hn,phase_zero]

theorem dot_relative (n : ι → ℤ) (E : ι → ℝ) (j : ι) :
    dot n (relative E j) = dot n E - (∑ i, n i:ℤ)*E j := by
  simp only [relative,dot,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,Int.cast_sum]

theorem relative_coefficients (n : ι → ℤ) (j : ι) :
    ∃ m : ι → ℤ, (∑ i, m i) = 0 ∧ ∀ X : ι → ℝ, dot m X = dot n (relative X j) := by
  classical
  refine ⟨fun i => n i - if i=j then ∑ l, n l else 0,?_,?_⟩
  · simp [Finset.sum_sub_distrib]
  intro X
  rw [dot_relative,dot,dot]
  simp [Int.cast_sub,sub_mul,Finset.sum_sub_distrib,ite_mul]

theorem RelativeCompatible.differences (h : RelativeCompatible E F) (j : ι) :
    Compatible (relative E j) (relative F j) := by
  intro n hn
  obtain ⟨m,hm,he⟩ := relative_coefficients n j
  rw [←he]
  exact h m hm ((he E).trans hn)

theorem phase_shift (x y z : ℝ) : ‖phase (x+z)-phase (y+z)‖ = ‖phase x-phase y‖ := by
  rw [phase_add,phase_add,←sub_mul,norm_mul,phase_norm,mul_one]

theorem phase_neg_shift (x y : ℝ) : ‖phase (-x)-phase (-y)‖ = ‖phase x-phase y‖ := by
  rw [phase_neg,phase_neg,←map_sub,RCLike.norm_conj]

theorem RelativeCompatible.recurs (h : RelativeCompatible E F) : RelativeRecurs E F := by
  intro L ε hε
  cases isEmpty_or_nonempty ι with
  | inl hi => exact ⟨L+1,0,lt_add_one _,fun i => isEmptyElim i⟩
  | inr hi =>
    obtain ⟨j⟩ := hi
    obtain ⟨t,ht,hx⟩ := (h.differences j).recurs L ε hε
    refine ⟨t,t*E j-F j,ht,fun i => ?_⟩
    rw [show t*E i = t*relative E j i + t*E j by unfold relative; ring,
      show t*E j-F j+F i = relative F j i+t*E j by unfold relative; ring,phase_shift]
    exact hx i

theorem RelativeSpans.recurs (h : RelativeSpans E F) : RelativeRecurs E F :=
  h.compatible.recurs

omit [Fintype ι] in
theorem RelativeRecurs.differences (h : RelativeRecurs E F) (j : ι) :
    Recurs (relative E j) (relative F j) := by
  intro L ε hε
  obtain ⟨t,w,ht,hx⟩ := h L (ε/2) (half_pos hε)
  refine ⟨t,ht,fun i => ?_⟩
  rw [←phase_shift _ _ (t*E j),show t*relative E j i+t*E j=t*E i by unfold relative; ring]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (phase (w+F i)) _).trans_lt
  have hh := hx j
  rw [←phase_shift _ _ (relative F j i),show w+F j+relative F j i=w+F i by
    unfold relative; ring,add_comm (t*E j),norm_sub_rev] at hh
  exact (add_lt_add (hx i) hh).trans_eq (add_halves ε)

theorem RelativeRecurs.compatible (h : RelativeRecurs E F) : RelativeCompatible E F := by
  intro n h₀ hn
  cases isEmpty_or_nonempty ι with
  | inl hi => simp [dot]
  | inr hi =>
    obtain ⟨j⟩ := hi
    have he := (h.differences j).compatible n
    simp only [dot_relative,h₀,Int.cast_zero,zero_mul,sub_zero] at he
    exact he hn

theorem relative_kronecker : RelativeRecurs E F ↔ RelativeCompatible E F :=
  ⟨RelativeRecurs.compatible,RelativeCompatible.recurs⟩

end Squeezing.Homogeneous
