import Kpz.Profile.LimitProjection

/-!
# Recovering the transported charge from its gradient

A centered tracial observable fixed by translation is zero. Hence a
closed subspace of centered observables invariant under a left shift
contains the charge transported through a cut whenever it contains
the difference of two adjacent cuts. This lets us work only on the
cyclic subspace where the spectral representation is scalar.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]


open Kpz.Fibre

lemma centered_fixed {v : Hs d} (hv : v ∈ H0) (hs : Sh (-1) v = v) : v = 0 := by
  let B : (H0 : Submodule ℂ (Hs d)) := ⟨v,hv⟩
  have shift (j : ℤ) : fibEquiv B (j+1) = fibEquiv B j := by
    have he : (⟨Sh (-1) (B : Hs d), Fibre.Sh_mem_H0 (-1) B.2⟩ :
        (H0 : Submodule ℂ (Hs d))) = B := Subtype.ext hs
    have e := fibEquiv_Sh (-1) B j
    rw [he,sub_neg_eq_add] at e
    exact e.symm
  have hB : fibEquiv B = 0 := by
    apply lp.ext
    funext j
    have hc (n : ℕ) : fibEquiv B (j+n) = fibEquiv B j := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,← add_assoc,shift,ih]
    have hm := Memℓp.summable (p := 2) (by norm_num) (lp.memℓp (fibEquiv B))
    have ht := hm.comp_injective (show Function.Injective (fun n : ℕ => j + n) by
      intro n m h
      dsimp only at h
      omega)
    have hz : Summable (fun _ : ℕ => ‖fibEquiv B j‖ ^ 2) := by
      simpa [Function.comp_def,hc] using ht
    have hh := (summable_const_iff _).mp hz
    exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hh))
  exact congrArg Subtype.val (fibEquiv.injective (hB.trans (map_zero _).symm))

theorem of_gradient {E : Submodule ℂ (Hs d)} (he : E ≤ H0)
    (hclosed : IsClosed (E : Set (Hs d))) (hsh : ∀ x, x ∈ E → Sh (-1) x ∈ E)
    {v : Hs d} (hv : v ∈ H0) (hg : v - Sh (-1) v ∈ E) : v ∈ E := by
  let _ : CompleteSpace E := hclosed.completeSpace_coe
  let w := v - E.starProjection v
  have hp := E.starProjection_apply_mem v
  have hw : w ∈ H0 := Submodule.sub_mem _ hv (he hp)
  have hd : Sh (-1) w - w ∈ E := by
    have h₁ := E.sub_mem hp (hsh _ hp)
    rw [show Sh (-1) w - w = (E.starProjection v - Sh (-1) (E.starProjection v)) -
      (v - Sh (-1) v) by dsimp only [w]; rw [map_sub]; abel]
    exact E.sub_mem h₁ hg
  have hor : ⟪Sh (-1) w - w,w⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal v) _ hd
  have heq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hor
  rw [sub_add_cancel,LinearIsometryEquiv.norm_map] at heq
  have ht : ‖Sh (-1) w - w‖ = 0 := by nlinarith
  have hzero := centered_fixed hw (sub_eq_zero.mp (norm_eq_zero.mp ht))
  rw [sub_eq_zero.mp hzero]
  exact hp

end Kpz.Profile.Cut
