import Kpz.Rows.Absorb
import Kpz.Rows.Finite.RowK

/-!
# Commutation of rows in `ℋ` (prop:rows-commute)

**prop:rows-commute**, `ℋ` part, from the finite-volume statement.

* `RowCommAt d s t u v`: the finite-volume channels commute,
  `𝒯^{(s,u)}_I 𝒯^{(t,v)}_I = 𝒯^{(t,v)}_I 𝒯^{(s,u)}_I` on `Alg_I` for every interval `I`.  In the
  manuscript this is the step "`𝐔 = 𝖱(δ) 𝐔' 𝖱(δ)^*` and cyclicity of the auxiliary trace" of the
  proof of prop:rows-commute, which rests on lem:interchange (eq:RLL); `rowCommAt` is that step
  (`Kpz.Rows.Finite.rows_commute`, through `TcU_eq_Tu`: the channel `TcU` is `Kpz.Rows.Finite.Tu` on all sites).
* `rows_commute_of_channels`: `T_{s,u} T_{t,v} = T_{t,v} T_{s,u}` on `ℋ`, given
  `RowCommAt d s t u v`; `rows_commute`, `rowsA_commute`: **prop:rows-commute** for all `s, t` and
  all real rapidities; `rows_commute_zero`: the zero-rapidity case used in Part I.

The proof is the manuscript's: `E_I T_{s,u} T_{t,v} O = 𝒯_I^{(s,u)} 𝒯_I^{(t,v)} O` for local `O`
(lem:row-basic (iii),(iv), `EL_Trow_Trow`); instead of the limit `a → -∞`, each word
coefficient is read off on an interval containing that word, and density of local vectors
(`mem_of_local`) gives the operator identity.
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset Complex Kpz.Lax Filter Topology
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.Setting

variable {d : ℕ} [NeZero d]

/-- A closed set containing every local vector is everything (local vectors are dense). -/
theorem mem_of_local {S : Set (Hs d)} (hS : IsClosed S)
    (h : ∀ (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), emb a r Y ∈ S) (v : Hs d) :
    v ∈ S := by
  have hsum := lp.hasSum_single (E := fun _ : Word d => ℂ) (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) v
  refine hS.mem_of_tendsto hsum (Eventually.of_forall fun F => ?_)
  set N := F.sup Setting.bd
  have hmem : ∑ w ∈ F, lp.single 2 w (v w) ∈ HL (Iv (-(N : ℤ)) (2 * N + 1)) :=
    Submodule.sum_mem _ fun w hw => single_mem_HL (fun x hx => by
      have h1 := natAbs_le_bd (Finset.mem_coe.1 hx)
      have h2 : Setting.bd w ≤ N := Finset.le_sup hw
      simp only [Iv, Set.mem_setOf_eq]; push_cast; omega) _
  rw [← emb_eq_of_mem hmem]
  exact h _ _ _

/-- Two bounded operators that agree on local vectors are equal. -/
theorem eq_of_local {A B : Hs d →L[ℂ] Hs d}
    (h : ∀ (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), A (emb a r Y) = B (emb a r Y)) :
    A = B :=
  ContinuousLinearMap.ext fun v => mem_of_local (S := {v | A v = B v})
    (isClosed_eq A.continuous B.continuous) h v

variable (d) in
/-- The finite-volume channels of the rows `(s,u)` and `(t,v)` commute on every `Alg_I`. -/
def RowCommAt (s t : ℕ) (u v : ℝ) : Prop :=
  ∀ (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ), (symGate s u).TcU ((symGate t v).TcU Y) = (symGate t v).TcU ((symGate s u).TcU Y)

/-- The finite row channel `𝒯^{(s,u)}_I` of `Kpz.Rows` is the channel of `Kpz.Rows.Finite` on all sites. -/
theorem TcU_eq_Tu {r : ℕ} (s : ℕ) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcU Y = Kpz.Rows.Finite.Tu s u Finset.univ Y := by
  unfold Kpz.Rows.Gate.TcU Kpz.Rows.Gate.Ug
  rw [Rg_fun_eq_Rop]
  exact (Kpz.Rows.Finite.Tu_univ s u Y).symm

/-- The adjoint channels agree. -/
theorem TcA_eq_TuAdj {r : ℕ} (s : ℕ) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcA Y = Kpz.Rows.Finite.TuAdj s u Finset.univ Y := by
  unfold Kpz.Rows.Gate.TcA Kpz.Rows.Gate.Ug
  rw [Rg_fun_eq_Rop]
  exact (Kpz.Rows.Finite.TuAdj_univ s u Y).symm

/-- **prop:rows-commute in finite volume** (from lem:interchange and Pieri's rule). -/
theorem rowCommAt (s t : ℕ) (u v : ℝ) : RowCommAt d s t u v := by
  intro r Y
  simp only [TcU_eq_Tu]
  exact Kpz.Rows.Finite.rows_commute u v Finset.univ Y

theorem Trow_comm_emb {s t : ℕ} {u v : ℝ} (h : RowCommAt d s t u v) (a : ℤ) (r : ℕ)
    (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).Trow ((symGate t v).Trow (emb a r Y)) = (symGate t v).Trow ((symGate s u).Trow (emb a r Y)) := by
  refine ext_coef fun w' => ?_
  set N : ℕ := Setting.bd w' + a.natAbs + r + 1
  have hI : Iv a r ⊆ Iv (-(N : ℤ)) (2 * N + 1) := fun y hy => by
    simp only [Iv, Set.mem_setOf_eq] at hy ⊢; push_cast; omega
  have hw' : SuppIn (Iv (-(N : ℤ)) (2 * N + 1)) w' := fun y hy => by
    have := natAbs_le_bd (Finset.mem_coe.1 hy)
    simp only [Iv, Set.mem_setOf_eq]; push_cast; omega
  have hx : emb a r Y ∈ HL (Set.Iic (-(N : ℤ) + ((2 * N + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono ((hI).trans (Iv_subset_Iic _ _)) (emb_mem a Y)
  have e1 := (symGate s u).EL_Trow_Trow (symGate t v) hx
  have e2 := (symGate t v).EL_Trow_Trow (symGate s u) hx
  rw [h] at e1
  calc ((symGate s u).Trow ((symGate t v).Trow (emb a r Y)) : Word d → ℂ) w'
      = (EL (Iv (-(N : ℤ)) (2 * N + 1)) ((symGate s u).Trow ((symGate t v).Trow (emb a r Y))) : Word d → ℂ) w' := by
        rw [EL, cproj_apply_pos _ hw']
    _ = (EL (Iv (-(N : ℤ)) (2 * N + 1)) ((symGate t v).Trow ((symGate s u).Trow (emb a r Y))) : Word d → ℂ) w' := by
        rw [e1, e2]
    _ = _ := by rw [EL, cproj_apply_pos _ hw']

/-- `T_{s,u} T_{t,v} = T_{t,v} T_{s,u}` when the finite-volume channels commute. -/
theorem rows_commute_of_channels {s t : ℕ} {u v : ℝ} (h : RowCommAt d s t u v) :
    (symGate (d := d) s u).Trow * (symGate t v).Trow = (symGate t v).Trow * (symGate s u).Trow :=
  eq_of_local fun a r Y => Trow_comm_emb h a r Y

/-- The zero-rapidity case (the only one used in Part I): `T_s T_t = T_t T_s`. -/
theorem rows_commute_zero (s t : ℕ) :
    (symGate s 0).Trow * (symGate t 0).Trow = (symGate (d := d) t 0).Trow * (symGate s 0).Trow :=
  rows_commute_of_channels (rowCommAt s t 0 0)

/-- **prop:rows-commute**: `T_{s,u} T_{t,v} = T_{t,v} T_{s,u}` on `ℋ` for all `s, t` and all real
rapidities. -/
theorem rows_commute (s t : ℕ) (u v : ℝ) :
    (symGate (d := d) s u).Trow * (symGate t v).Trow = (symGate t v).Trow * (symGate s u).Trow :=
  rows_commute_of_channels (rowCommAt s t u v)

/-- The adjoints commute as well. -/
theorem rowsA_commute (s t : ℕ) (u v : ℝ) :
    (symGate (d := d) s u).TrowA * (symGate t v).TrowA = (symGate t v).TrowA * (symGate s u).TrowA := by
  have := congrArg ContinuousLinearMap.adjoint (rows_commute (d := d) s t u v)
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp] at this
  simp only [ContinuousLinearMap.mul_def, Kpz.Rows.Gate.TrowA]
  exact this.symm

end Kpz.Rows
