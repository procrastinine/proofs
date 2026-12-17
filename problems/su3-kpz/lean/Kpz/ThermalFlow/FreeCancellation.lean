import Kpz.ThermalFlow.BoundaryMean
import Kpz.ThermalRegister.CutFixed
import Kpz.Setting.OpenChain

/-!
# A current inside a free Gibbs interval

Write the current at a cut as a commutator with the spin to its left.
A sweep moves the Hamiltonian past the cut up to its two endpoint
corrections. The outgoing correction is disjoint from the spin, while
the Gibbs density kills the commutator with the Hamiltonian. Only the
incoming correction remains, and it is enough to retain the marginal
on the left of the cut.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


variable [NeZero d] {η : Bond d} {q : One d} {R : Gate α d} {x k : ℕ}

lemma continuity (hc : η.Conserves q) (hx : x+2 ≤ n) :
    adM (η.HZ 0 n) (padL d 0 n 0 (x+1) (sumSpin q (x+1))) =
      Complex.I • padL d 0 n x 2 (η.jcur2 q) := by
  have h := η.KΛ_qL hc 0 (L:=n) (x+1) (by omega) hx
  have he : emb 0 n (padL d 0 n 0 (x+1) (sumSpin q (x+1))) = qL q 0 (x+1) := by
    rw [emb_padL (by omega)]
    simpa [sumSpin] using emb_total q 0 (x+1)
  rw [← he,η.KΛ_emb,show (0:ℤ) + (↑(x+1:ℕ):ℤ) - 1 = 0+x by omega,
    Bond.jv,← emb_padL hx,← emb_smul] at h
  have h' := congrArg (toMat (d:=d) 0 n) h
  rw [toMat_emb,toMat_emb] at h'
  exact h'

omit [NeZero d] in
lemma train_ad {U H B C X : Mat α} (hu : Uᴴ * U = 1)
    (ht : SemiconjBy U (H+B) (H+C)) (hx : Commute C X) :
    Uᴴ * adM H X * U = adM H (Uᴴ*X*U) + adM B (Uᴴ*X*U) := by
  have ht' : Uᴴ * (H+C) = (H+B) * Uᴴ := by
    have hf := congrArg (fun Z => Uᴴ * Z * Uᴴ) ht.eq
    simp only [← Matrix.mul_assoc,hu,Matrix.one_mul] at hf
    rw [Matrix.mul_assoc _ U Uᴴ,mul_eq_one_comm.mp hu,Matrix.mul_one] at hf
    exact hf.symm
  have he : adM H X = adM (H+C) X := by
    rw [ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add,hx.eq,add_sub_add_right_eq_sub]
  rw [he,ad_apply,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Uᴴ (H+C),ht',
    ← Matrix.mul_assoc Uᴴ X,Matrix.mul_assoc _ (H+C),← ht.eq]
  simp only [ad_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

lemma reduced_current (T : Train η R) (β : ℝ) {Q J : Obs d (n+1)}
    (he : adM (η.HZ 0 (n+1)) Q = Complex.I • J)
    (hx : Commute (T.C n true) (siteHom α _ Q)) :
    Complex.I • contract (freeState η β (n+1)) (swept R J) =
      contract (freeState η β (n+1)) (adM (T.C n false) (swept R Q)) := by
  have hm := train_ad R.Ug_unitary.1 (T.slide n) hx
  have hh : adM (Auxiliary.free η α n) (siteHom α _ Q) = Complex.I • siteHom α _ J := by
    rw [Auxiliary.free,ad_apply,← map_mul,← map_mul,← map_sub,← ad_apply,he,map_smul]
  rw [hh,Matrix.mul_smul,smul_mul_assoc] at hm
  have hg := congrArg (contract (freeState η β (n+1))) hm
  have hc : Commute (freeState η β (n+1)) (η.HZ 0 (n+1)) :=
    (commute_weight _ _ (Commute.refl _)).smul_left _
  rw [map_smul,map_add,ad_apply,Auxiliary.free,map_sub,contract_cycle hc,sub_self,zero_add] at hg
  exact hg

lemma prefix_entry (T : Train η R) (h : T.FixedEnds) :
    T.C (x+1+k) false = pad (x+1+(k+1)) 0 (T.C x false) := by
  obtain ⟨Y,hY⟩ := h
  rw [hY,hY]
  have he {l : ℕ} (i : Fin l) (a b : α) :
      block a b (thA i (Y false)) = loc i (block a b (Y false)) := rfl
  refine ext_blocks fun a b => ?_
  change _ = padL d 0 (x+1+(k+1)) 0 (x+1) (block a b (thA (endSite false x) (Y false)))
  rw [he,he]
  exact (padL_loc (by omega : 0+(x+1) ≤ x+1+(k+1)) 0 (endSite false x)
    (endSite false (x+1+k)) rfl _).symm

variable [Nonempty α]

set_option maxHeartbeats 800000 in
theorem free_current (T : Train η R) (h : T.FixedEnds) (hc : η.Conserves q)
    (β : ℝ) (x k : ℕ) :
    let n := x+1+(k+1)
    ‖contract (freeState η β n) (swept R (padL d 0 n x 2 (η.jcur2 q)))‖ =
      ‖contract (marginal 0 (x+1) (freeState η β n))
        (adM (T.C x false) (swept R (sumSpin q (x+1))))‖ := by
  let D := front (x+1) (k+1) (sumSpin q (x+1))
  have hh : Commute (T.C (x+1+k) true) (siteHom α _ D) := by
    exact (T.local_term _ true).site D (prefix_before (m:=k+1)
      (sumSpin q (x+1)) (endSite true (x+1+k)) (by simp [endSite]))
  have he := congrArg norm (reduced_current (n:=x+1+k) T β (continuity hc (by omega : x+2 ≤ x+1+(k+1))) hh)
  rw [norm_smul,Complex.norm_I,one_mul,prefix_entry T h] at he
  change _ = ‖contract (freeState η β (x+1+(k+1)))
    (adM (pad (x+1+(k+1)) 0 (T.C x false)) (swept R (front (x+1) (k+1) (sumSpin q (x+1)))))‖ at he
  rw [swept_front,ad_apply,← pad_mul _ _ (by omega : 0+(x+1) ≤ x+1+(k+1)),
    ← pad_mul _ _ (by omega : 0+(x+1) ≤ x+1+(k+1)),
    ← map_sub,contract_marginal] at he
  exact he

end Kpz.ThermalFlow
