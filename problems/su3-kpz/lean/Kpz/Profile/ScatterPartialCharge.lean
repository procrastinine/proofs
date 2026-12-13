import Kpz.Profile.ScatterChargeKernel
import Kpz.Profile.ScatterCrossTrace

/-!
# Partial traces of invariant two-register operators

An operator commuting with the diagonal action has a scalar marginal
on either register. Testing against a one-register matrix reduces
this assertion to the scalar commutant of the rectangle.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

open Braid

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

lemma tau_site_partial (A : Mat κ) (Z : Mat (ι × κ)) :
    tauA (A * ptrA Z) = tauA (siteHom ι κ A * Z) := by
  rw [tauA,tauA,trace_mul_ptrA,Fintype.card_prod,Nat.cast_mul,mul_inv]
  ring

lemma tau_aux_partial (A : Mat ι) (Z : Mat (ι × κ)) :
    tauA (A * ptrS Z) = tauA (auxHom ι κ A * Z) := by
  rw [← partial_aux_mul,trace_partial]

lemma tau_ext {A B : Mat ι} (h : ∀ X, tauA (X * A) = tauA (X * B)) : A = B := by
  ext i j
  have he := h (Matrix.single j i 1)
  rw [tauA,tauA,Matrix.trace_single_mul,Matrix.trace_single_mul,one_smul,one_smul] at he
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) he

lemma tau_cyclic (A B : Mat ι) : tauA (A*B) = tauA (B*A) := by
  rw [tauA,tauA,trace_mul_comm]

lemma partial_commute (f : Mat ι →ₐ[ℂ] Mat κ) {N X : Mat ι} {Z W : Mat κ}
    (ht : ∀ A, tauA (A * N) = tauA (f A * Z)) (hc : Commute Z (f X + W))
    (hw : ∀ A, Commute W (f A)) : Commute N X := by
  apply tau_ext
  intro Y
  have he : tauA (f X * (f Y * Z)) = tauA (f Y * (f X * Z)) := by
    have h₁ : tauA ((f X + W) * (f Y * Z)) = tauA (f Y * ((f X + W) * Z)) := by
      rw [tau_cyclic,Matrix.mul_assoc,hc.eq]
    rw [Matrix.add_mul,tauA_add,Matrix.add_mul (f X),Matrix.mul_add,tauA_add,
      ← Matrix.mul_assoc W, (hw Y).eq,Matrix.mul_assoc _ W] at h₁
    exact add_right_cancel h₁
  rw [← Matrix.mul_assoc,tau_cyclic,← Matrix.mul_assoc,← Matrix.mul_assoc,ht,ht,map_mul,map_mul,
    Matrix.mul_assoc,Matrix.mul_assoc,he]

namespace RectangleModule

variable {d a s : ℕ} [NeZero d] (R : RectangleModule ι d a s)
  {M L : Mat (ι × ι)}

def Simultaneous (M : Mat (ι × ι)) : Prop := ∀ q : Mat (Fin d), Commute M (R.pairCharge q)

namespace Simultaneous

variable {R}

lemma mul (h : R.Simultaneous M) (g : R.Simultaneous L) : R.Simultaneous (M*L) :=
  fun q => (h q).mul_left (g q)

lemma center (h : R.Simultaneous M) (c : ℂ) : R.Simultaneous (M - c • 1) :=
  fun q => (h q).sub_left ((Commute.one_left _).smul_left _)

lemma entry (h : R.Simultaneous M) (i j : Fin d) :
    Commute M (auxHom ι ι (R.X i j) + siteHom ι ι (R.X i j)) := by
  have he := h (Matrix.single j i 1)
  rw [pairCharge,R.action_single,one_smul] at he
  exact he

lemma site (h : R.Simultaneous M) : ptrA M = tauA M • 1 := by
  obtain ⟨c,hc⟩ := R.commutant (ptrA M) fun i j => partial_commute (siteHom ι ι)
    (fun A => tau_site_partial A M) (by rw [add_comm]; exact h.entry i j)
    (fun _ => aux_site_comm _ _)
  have ht := tau_site_partial 1 M
  rw [map_one,Matrix.one_mul,Matrix.one_mul,hc,tauA_smul,tauA_one,mul_one] at ht
  rw [hc,ht]

lemma aux (h : R.Simultaneous M) : ptrS M = tauA M • 1 := by
  obtain ⟨c,hc⟩ := R.commutant (ptrS M) fun i j => partial_commute (auxHom ι ι)
    (fun A => tau_aux_partial A M) (h.entry i j) (fun _ => (aux_site_comm _ _).symm)
  have ht := trace_partial M
  rw [hc,tauA_smul,tauA_one,mul_one] at ht
  rw [hc,ht]

lemma site_test (h : R.Simultaneous M) (A : Mat ι) :
    tauA (siteHom ι ι A * M) = tauA A * tauA M := by
  rw [← tau_site_partial,h.site,Matrix.mul_smul,Matrix.mul_one,tauA_smul,mul_comm]

lemma aux_test (h : R.Simultaneous M) (A : Mat ι) :
    tauA (auxHom ι ι A * M) = tauA A * tauA M := by
  rw [← tau_aux_partial,h.aux,Matrix.mul_smul,Matrix.mul_one,tauA_smul,mul_comm]

end Simultaneous

end RectangleModule
end Kpz.Profile.Scatter
