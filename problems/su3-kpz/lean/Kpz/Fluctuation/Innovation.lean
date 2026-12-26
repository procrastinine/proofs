import Kpz.Fluctuation.Prediction
import Kpz.Fluctuation.SpinStep

/-!
# A prediction of the register after one site

The partial trace over a fresh site splits the update orthogonally
into a deterministic drift and a centred increment. An estimate of
the outgoing colours suffices to predict this increment.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]

open Kpz.Profile.Scatter

def residual (Y : Pair α d) := Y - auxHom α (Fin d) (ptrS Y)

omit [Nonempty α] in
lemma residual_zero (Y : Pair α d) : ptrS (residual Y) = 0 := by
  rw [residual,ptrS_sub,ptrS_auxHom,sub_self]

omit [NeZero d] [Nonempty α] in
lemma residual_sub (Y Z : Pair α d) : residual Y - residual Z = residual (Y-Z) := by
  rw [residual,residual,residual,ptrS_sub,map_sub]
  abel

omit [Nonempty α] in
lemma orthogonal (X : Mat α) {Y : Pair α d} (hy : ptrS Y = 0) :
    ms (auxHom α (Fin d) X + Y) = ms X + ms Y := by
  rw [ms_add,ms_aux,conjTranspose_auxHom,← trace_right,aux_mul_ptrS,hy,
    Matrix.mul_zero,ntr_zero,Complex.zero_re,mul_zero,add_zero]

omit [Nonempty α] in
lemma residual_le (Y : Pair α d) : ms (residual Y) ≤ ms Y := by
  have h := orthogonal (ptrS Y) (residual_zero Y)
  rw [residual,add_sub_cancel] at h
  exact h.symm.le.trans' (le_add_of_nonneg_left (ms_nonneg _))

def increment (O : Colours (α × Fin d) d) (i j : Fin d) :=
  residual (siteHom α (Fin d) (eu j i) - O j i)

def advance (P : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (O : Colours (α × Fin d) d) : Colours (α × Fin d) d := fun i j =>
  auxHom α (Fin d) (((1-‖z‖^2:ℝ):ℂ) • P i j + ((‖z‖^2:ℝ):ℂ) • (c i j • 1)) +
    z • increment O i j

omit [Nonempty α] in
theorem advance_error (P F : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (O B : Colours (α × Fin d) d) :
    separation (advance P c z O) (advance F c z B) ≤
      (1-‖z‖^2)^2 * separation P F + ‖z‖^2 * separation O B := by
  have h (i j : Fin d) : ms (advance P c z O i j - advance F c z B i j) ≤
      (1-‖z‖^2)^2 * ms (P i j-F i j) + ‖z‖^2 * ms (O j i-B j i) := by
    rw [advance,advance,add_sub_add_comm,← map_sub,add_sub_add_right_eq_sub,← smul_sub,
      ← smul_sub,increment,increment,residual_sub,sub_sub_sub_cancel_left]
    rw [orthogonal _ (by rw [ptrS_smul,residual_zero,smul_zero]),ms_scale,ms_scale,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hh := residual_le (B j i - O j i)
    have he : ms (B j i - O j i) = ms (O j i - B j i) := by
      rw [← neg_sub,ms,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,ms]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hh.trans_eq he) (sq_nonneg _)) _
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans_eq ?_
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,separation]
  rw [sum_comm (f:=fun i j => ms (O j i-B j i))]

variable {G : Gate α d} {X : Colours α d} {z : ℂ} {c : Fin d → Fin d → ℂ}

def AffineEntry (G : Gate α d) (X : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ) : Prop :=
  ∀ i j, entries G i j = c i j • 1 + z • X j i

omit [Nonempty α] in
lemma entry_update (h : Carries G X z) (hc : AffineEntry G X c z) (i j : Fin d) :
    G.Rᴴ * auxHom α (Fin d) (entries G i j) * G.R =
      advance (entries G) c z (output G) i j := by
  rw [advance,hc,map_add,map_smul,map_one,map_smul,Matrix.mul_add,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    G.unit_left,h.conjugate,update,increment,residual,ptrS_sub,h.mean,sub_add_cancel_left]
  simp only [map_add,map_smul,map_one,map_neg]
  push_cast
  module

omit [Nonempty α] in
lemma entry_step (h : Carries G X z) (hc : AffineEntry G X c z) (n : ℕ) (i j : Fin d) :
    sweepHom G (n+1) (entries G i j) = attach α d n (advance (placed (sweepHom G n)
      (entries G)) c z (output (spectatorGate (sweepHom G n) (sweepHom_adj G n) G)) i j) := by
  let f := sweepHom G n
  let hf := sweepHom_adj G n
  have h₁ : AffineEntry (spectatorGate f hf G) (placed f X) c z := by
    intro a b
    change f (entries G a b) = _ + z • f (X b a)
    rw [hc,map_add,map_smul,map_one,map_smul]
  rw [sweep_extra,map_mul (Kpz.Profile.Cut.extend _ _),map_mul (Kpz.Profile.Cut.extend _ _),
    Kpz.Profile.Cut.extend_auxHom,← Kpz.Profile.Cut.extend_adj _ hf]
  exact congrArg _ (entry_update (h.place f hf) h₁ i j)

end Kpz.Fluctuation
