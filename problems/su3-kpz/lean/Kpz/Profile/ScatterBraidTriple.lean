import Kpz.Profile.ScatterBraidRoots

/-!
# The commutant of three factors with different shifts

The two outer factors follow from the root calculation. At an
ordinary point both are invertible, so they can be cancelled to
recover the middle factor.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℝ} {a b c : ℂ}
  {J A B C : Matrix ι ι ℂ}

lemma commute_of_triple (hr : 1 ≤ r) (ha : Apart a b) (hb : Apart b c) (hc : Apart a c)
    (hA : A * A = (r:ℂ)^2 • 1) (hB : B * B = (r:ℂ)^2 • 1)
    (hC : C * C = (r:ℂ)^2 • 1)
    (h : ∀ z : ℂ, Commute J (shifted A (z+a) * shifted B (z+b) * shifted C (z+c))) :
    Commute J A ∧ Commute J B ∧ Commute J C := by
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h₁ : Commute J A := by
    apply commute_of_off_diagonal hr'
    · have he := h (r-a)
      rw [sub_add_cancel, Matrix.mul_assoc] at he
      exact off_diagonal_left hA ((ha.upper hr hB).mul (hc.upper hr hC)) he
    have he := h (-(r:ℂ)-a)
    rw [sub_add_cancel, Matrix.mul_assoc] at he
    have h₀ := off_diagonal_left (x := -(r:ℂ)) (A := A) (by rwa [neg_sq])
      ((ha.lower hr hB).mul (hc.lower hr hC)) he
    rwa [neg_neg] at h₀
  have h₃ : Commute J C := by
    apply commute_of_off_diagonal hr'
    · have he := h (-(r:ℂ)-c)
      rw [sub_add_cancel] at he
      have h₀ := off_diagonal_right (x := -(r:ℂ)) (A := C) (by rwa [neg_sq])
        ((hc.symm.lower hr hA).mul (hb.symm.lower hr hB)) he
      rwa [neg_neg] at h₀
    have he := h (r-c)
    rw [sub_add_cancel] at he
    exact off_diagonal_right hC ((hc.symm.upper hr hA).mul (hb.symm.upper hr hB)) he
  refine ⟨h₁, ?_, h₃⟩
  have he := h (r-b)
  rw [sub_add_cancel] at he
  have h₀ : Commute J (shifted B r) := by
    have hp : Commute J (shifted A ((r:ℂ)-b+a)) :=
      h₁.add_right ((Commute.one_right _).smul_right _)
    have hq : Commute J (shifted C ((r:ℂ)-b+c)) :=
      h₃.add_right ((Commute.one_right _).smul_right _)
    show J * shifted B r = shifted B r * J
    apply (ha.symm.upper hr hA).mul_left_cancel
    apply (hb.upper hr hC).mul_right_cancel
    rw [← Matrix.mul_assoc, ← hp.eq, Matrix.mul_assoc J, Matrix.mul_assoc J,
      he.eq, ← Matrix.mul_assoc, Matrix.mul_assoc (_ * _), ← hq.eq, ← Matrix.mul_assoc]
  simpa only [shifted, add_sub_cancel_right] using
    h₀.sub_right ((Commute.one_right J).smul_right (r:ℂ))

variable [Nonempty ι] {d : ℕ} [NeZero d]

abbrev Action (ι : Type) (d : ℕ) := Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)

def triple (X Y Z : Action ι d) (a b c z : ℂ) :=
  (X + (z+a) • 1) * (Y + (z+b) • 1) * (Z + (z+c) • 1)

lemma separate_triple {X Y Z : Action ι d}
    (hr : 1 ≤ r) (ha : Apart a b) (hb : Apart b c) (hc : Apart a c)
    (hX : TwoPoint X r) (hY : TwoPoint Y r) (hZ : TwoPoint Z r)
    (h : ∀ z : ℂ, Intertwines J (triple X Y Z a b c z) (triple X Y Z a b c z)) :
    Intertwines J X X ∧ Intertwines J Y Y ∧ Intertwines J Z Z := by
  have he := commute_of_triple (J := auxHom ι (Fin d) J) (A := flatten X)
    (B := flatten Y) (C := flatten Z) hr ha hb hc
    (by rw [← map_mul, hX.square, map_smul, map_one])
    (by rw [← map_mul, hY.square, map_smul, map_one])
    (by rw [← map_mul, hZ.square, map_smul, map_one])
  have hh := he (fun z => by
    simpa only [triple, map_mul, map_add, map_smul, map_one, shifted, Commute, SemiconjBy]
      using (h z).flatten_eq)
  exact ⟨flatten_intertwines hh.1.eq, flatten_intertwines hh.2.1.eq, flatten_intertwines hh.2.2.eq⟩

end Kpz.Profile.Scatter.Braid
