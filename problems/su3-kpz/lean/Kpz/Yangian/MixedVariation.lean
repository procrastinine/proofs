import Kpz.Yangian.MixedRow

/-!
# First variations at distant rapidities

A variation includes the values on the row and on its adjoint. It is
linear over the complex numbers. Subtracting one commutator from both
parts preserves the linearized unitarity equation. No reality condition
on the generator of this commutator is necessary.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.Mixed

variable {α β γ : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  {I J : Type}

open Kpz.Profile.Cut

variable {N : ℕ} {G : LieAlg N} {V : Rep G γ}

structure Variation (T : I → Mat α) (A C H : ℝ → Mat α) : Prop where
  affine : Affine C
  dual : Affine H
  symmetry : ∀ x a, Commute (C x) (T a)
  trace_zero : ∀ x, trace (C x) = 0
  unit : ∀ x, H x * A x + (A x)ᴴ * C x = 0

namespace Variation

variable {T : I → Mat α} {A C H : ℝ → Mat α}

lemma change (h : Variation T A C H) (ha : Monic A)
    (hs : ∀ x a, Commute (A x) (T a)) (hu : ∀ x, ∃ r : ℂ, (A x)ᴴ * A x = r • 1)
    {X : Mat α} (hx : ∀ a, Commute X (T a)) :
    Variation T A (fun t => C t - adM X (A t)) (fun t => H t - adM X (A t)ᴴ) where
  affine := h.affine.sub (ha.ad X)
  dual := h.dual.sub (ha.star.ad X)
  symmetry x a := (h.symmetry x a).sub_left
    (((hx a).mul_left (hs x a)).sub_left ((hs x a).mul_left (hx a)))
  trace_zero x := by
    rw [trace_sub,h.trace_zero,ad_apply,trace_sub,trace_mul_comm,sub_self,sub_zero]
  unit x := by
    obtain ⟨r,hr⟩ := hu x
    have hh : adM X (A x)ᴴ * A x + (A x)ᴴ * adM X (A x) = 0 := by
      rw [← ad_mul,hr,map_smul,ad_apply,mul_one,one_mul,sub_self,smul_zero]
    rw [sub_mul,mul_sub,sub_add_sub_comm,h.unit,hh,sub_zero]

lemma constant (h : Variation T A C H) (ha : Monic A) (he : C 1 - C 0 = 0) :
    (∀ t, H t = - C 0) ∧ (∀ t, (A t)ᴴ * C 0 = C 0 * A t) := by
  have e (x) := h.unit x
  have hz (x) : H x * A x + (A x)ᴴ * C 0 = 0 := by
    rw [← h.affine.constant he x]
    exact e x
  have hh := adjoint_constant ha h.dual _ hz
  refine ⟨hh,fun x => ?_⟩
  have h1 := hz x
  rw [hh x,neg_mul,neg_add_eq_zero] at h1
  exact h1.symm

omit [DecidableEq α] in
lemma slope_trace (h : Variation T A C H) : trace (C 1 - C 0) = 0 := by
  rw [trace_sub,h.trace_zero,h.trace_zero,sub_zero]

omit [DecidableEq α] in
lemma slope_comm (h : Variation T A C H) (a) : Commute (C 1 - C 0) (T a) :=
  (h.symmetry 1 a).sub_left (h.symmetry 0 a)

end Variation

namespace Row

variable (A : Row V α) (B : Row V β)

lemma sym_left (x : ℝ) (a : Fin N) : Commute (A.first x) (A.total B a) :=
  left_commutes (B.T a) (A.symmetry x a)

lemma sym_right (x : ℝ) (a : Fin N) : Commute (B.second x) (A.total B a) :=
  right_commutes (A.T a) (B.symmetry x a)

lemma first_unit (x : ℝ) : ∃ r : ℂ, (A.first (β:=β) x)ᴴ * A.first x = r • 1 := by
  obtain ⟨r,hr,_⟩ := A.unit x
  exact ⟨r,by rw [first,left_adj,← map_mul,hr,map_smul,map_one]⟩

lemma second_unit (x : ℝ) : ∃ r : ℂ, (B.second (α:=α) x)ᴴ * B.second x = r • 1 := by
  obtain ⟨r,hr,_⟩ := B.unit x
  exact ⟨r,by rw [second,right_adj,← map_mul,hr,map_smul,map_one]⟩

variable [Nonempty α] [Nonempty β] [Nonempty γ]
  {C H D K : ℝ → PairM (α × β) γ}

lemma no_slope (hc : Variation (A.total B) A.first C H)
    (h : C 1 - C 0 + (D 1 - D 0) = 0)
    (h1 : ∀ t, ∃ Z, C t = left α β γ Z)
    (h2 : ∀ t, ∃ Z, D t = right α β γ Z) :
    C 1 - C 0 = 0 ∧ D 1 - D 0 = 0 := by
  obtain ⟨U,hU⟩ := h1 0
  obtain ⟨U',hU'⟩ := h1 1
  obtain ⟨W,hW⟩ := h2 0
  obtain ⟨W',hW'⟩ := h2 1
  have he : C 1 - C 0 = left α β γ (U' - U) := by rw [hU',hU,map_sub]
  have hf : left α β γ (U' - U) = right α β γ (W - W') := by
    rw [← he,map_sub,← hW,← hW',eq_neg_of_add_eq_zero_left h,neg_sub]
  have hz := shared_zero V (A.T₂ B) hf (he ▸ hc.slope_trace) (he ▸ hc.slope_comm)
  rw [he] at h ⊢
  rw [hz,zero_add] at h
  exact ⟨hz,h⟩

end Row
end Kpz.Yangian.Mixed
