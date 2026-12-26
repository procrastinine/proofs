import Kpz.Graded.Energy
import Kpz.Graded.Row

/-!
# Placing the energy commutator on the chain

We identify the three tensor factors with three consecutive lattice sites.
This gives the local identity in the same finite frames that define the generator.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Rows Kpz.CurrentBound

namespace Kpz.Graded

variable {d : ℕ} [NeZero d]

private def tripleEquiv (d : ℕ) : Fin d × Fin d × Fin d ≃ Cfg d 3 where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun w := (w 0,w 1,w 2)
  left_inv _ := rfl
  right_inv w := by funext i; fin_cases i <;> rfl

private lemma pad_first (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) (w w' : Cfg d 3) :
    padL d 0 3 0 2 M w w' = M ![w 0, w 1] ![w' 0, w' 1] * (if w 2 = w' 2 then 1 else 0) := by
  rw [complete_two M, map_sum, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, padL_tp2 (by decide), Matrix.smul_apply, Matrix.smul_apply]
  change _ • (loc (0 : Fin 3) (fL (v 0)) * loc (1 : Fin 3) (fL (v 1))) w w' = _
  simp [tp2, ← tpv_update_one, tpv_mul, tpv, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.one_apply, Function.update]

private lemma pad_last (M : Matrix (Cfg d 2) (Cfg d 2) ℂ) (w w' : Cfg d 3) :
    padL d 0 3 1 2 M w w' = (if w 0 = w' 0 then 1 else 0) * M ![w 1, w 2] ![w' 1, w' 2] := by
  rw [complete_two M, map_sum, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, padL_tp2 (by decide), Matrix.smul_apply, Matrix.smul_apply]
  change _ • (loc (1 : Fin 3) (fL (v 0)) * loc (2 : Fin 3) (fL (v 1))) w w' = _
  simp [tp2, ← tpv_update_one, tpv_mul, tpv, Fin.prod_univ_three, Fin.prod_univ_two,
    Matrix.one_apply, Function.update, mul_comm]

variable (odd : Fin d → Prop) [DecidablePred odd]

private lemma embed_swaps :
    let e := reindexAlgEquiv ℂ ℂ (tripleEquiv d)
    e (emb12 (κ' := Fin d) (swapM odd)) = padL d 0 3 0 2 (bond odd).h ∧
    e (emb23 (ι := Fin d) (swapM odd)) = padL d 0 3 1 2 (bond odd).h := by
  let e := reindexAlgEquiv ℂ ℂ (tripleEquiv d)
  have hA : e (emb12 (κ' := Fin d) (swapM odd)) = padL d 0 3 0 2 (bond odd).h := by
    ext w w'
    rw [pad_first, show (bond odd).h = toCfg (swapM odd) by rfl, toCfg_apply]
    rfl
  have hB : e (emb23 (ι := Fin d) (swapM odd)) = padL d 0 3 1 2 (bond odd).h := by
    ext w w'
    rw [pad_last, show (bond odd).h = toCfg (swapM odd) by rfl, toCfg_apply]
    rfl
  exact ⟨hA,hB⟩

theorem braid_sites :
    let A := padL d 0 3 0 2 (bond odd).h
    let B := padL d 0 3 1 2 (bond odd).h
    A * B * A = B * A * B := by
  let e := reindexAlgEquiv ℂ ℂ (tripleEquiv d)
  obtain ⟨hA,hB⟩ := embed_swaps odd
  have h := congrArg e (graded_braid odd)
  unfold e at h
  simp only [map_mul,hA,hB] at h
  exact h

theorem energy_sites :
    let A := padL d 0 3 0 2 (bond odd).h
    let B := padL d 0 3 1 2 (bond odd).h
    (A+B) * (A*B-B*A) - (A*B-B*A) * (A+B) = 2 * (B-A) := by
  let e := reindexAlgEquiv ℂ ℂ (tripleEquiv d)
  obtain ⟨hA,hB⟩ := embed_swaps odd
  have h := congrArg e (energy_commutator odd)
  unfold e at h
  simp only [map_sub, map_mul, map_add, map_ofNat, hA, hB] at h
  exact h

end Kpz.Graded
