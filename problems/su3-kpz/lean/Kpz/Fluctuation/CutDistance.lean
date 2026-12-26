import Kpz.Fluctuation.Descent
import Kpz.Profile.WaveLagChannel

/-!
# From finite predictions to thermodynamic cuts

A local measurement at the end of an interval has the same overlap
with the infinite-chain cut as with the finite register. Projection
can only decrease the squared norm, so the finite prediction error
also bounds the error in the tracial Hilbert space.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {G : ∀ N, Gate (A N) d} {z : ℕ → ℂ} {ξ : ℂ}
  {P : ∀ N, Colours (A N) d}

open Kpz.Profile.Cut

lemma cut_pairing (U : Gate α d) (Q : Mat α) (x : ℤ) (Y : ChainOp d n) :
    ⟪emb (x+1-n) n Y, U.bn Q x⟫_ℂ =
      ntr ((siteHom α (Cfg d n) Y)ᴴ * sweepHom U n Q) := by
  have hc : (x+1-n : ℤ) + n - 1 ≤ x := by omega
  rw [inner_emb_left,U.toMat_bn_channel hc,show (x-(x+1-n+n-1)).toNat=0 by omega,
    Function.iterate_zero_apply,inner_emb,Gate.Tb,map_one,Matrix.mul_one,
    Finite.trace_mul_ptrA,ntr,conjTranspose_siteHom,sweepHom_apply,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,mul_inv]
  ring

omit [NeZero d] in
lemma ms_embedding {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    (f : Mat α →ₐ[ℂ] Mat β) (hf : ∀ A, (f A)ᴴ = f Aᴴ) (X : Mat α) : ms (f X) = ms X := by
  rw [ms,hf,← map_mul]
  exact congrArg Complex.re (ntr_embedding f.toLinearMap (map_one f) (map_mul f) _)

lemma cut_distance (U : Gate α d) (Q : Mat α) (x : ℤ) (Y : ChainOp d n) :
    ‖U.bn Q x - emb (x+1-n) n Y‖^2 ≤ ms (sweepHom U n Q - siteHom α _ Y) := by
  have hn : ‖U.bn Q x‖^2 ≤ ms Q := by
    change ‖U.bn Q x‖^2 ≤ (Gate.tauA (Qᴴ * Q)).re
    rw [← normalizedHS_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_bn_le _) _
  have he (B C : Mat (α × Cfg d n)) : ms (B-C) = ms (C-B) := by
    rw [← neg_sub,ms,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg,ms]
  rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,cut_pairing,norm_emb,
    ← ms_nrmA,he,
    ms_sub,ms_embedding _ (fun _ => conjTranspose_siteHom _),
    ms_embedding _ (sweepHom_adj U n)]
  linarith

omit [Nonempty α] [NeZero d] in
lemma entry_le (X Y : Colours α d) (i j : Fin d) :
    ms (X i j-Y i j) ≤ separation X Y := by
  exact (single_le_sum (s:=univ) (f:=fun b => ms (X i b-Y i b))
    (fun _ _ => ms_nonneg _) (mem_univ j)).trans
      (single_le_sum (s:=univ) (f:=fun a => ∑ b, ms (X a b-Y a b))
        (fun _ _ => sum_nonneg fun _ _ => ms_nonneg _) (mem_univ i))

lemma cut_entry (U : Gate α d) (x : ℤ) (F : Colours (Cfg d n) d) (i j : Fin d) :
    ‖U.bn (entries U i j) x - emb (x+1-n) n (F i j)‖^2 ≤
      separation (entries (past U n)) (placed (siteHom α _) F) :=
  (cut_distance U (entries U i j) x (F i j)).trans
    (entry_le (entries (past U n)) (placed (siteHom α _) F) i j)

end Kpz.Fluctuation
