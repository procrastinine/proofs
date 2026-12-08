import Kpz.Fibre.Package
import Kpz.LaxFamily.OneSite

/-!
# The chain of a Lax-family setting

The setting of sec:groups-axioms, `Kpz.LaxFamily.Setting N n`, gives a bond
`S.h` on `V ⊗ V = ℂ^{Fin n × Fin n}` and charges `q = π_V(y)`. This file transports them to the
two-site configuration space `Cfg n 2 = Fin 2 → Fin n` of the word Hilbert space and applies
`Kpz.Setting.Bond.chainData`.

* `toCfg`: the reindexing `Fin n × Fin n ≃ Cfg n 2`, an algebra isomorphism that preserves
  traces and adjoints and sends `A ⊗ 1`, `1 ⊗ A` to `loc 0 A`, `loc 1 A`.
* `bondOf S`: the Hermitian bond `toCfg S.h`; `bondOf_conserves`: it conserves `π_V(y)`
  (lem:lf-current, first assertion; from the invariance of `h`).
* `jcur2_bondOf`: the two-site current `i[h, 1 ⊗ q]` of the chain is `toCfg` of the current
  `curOf S y` of lem:lf-current.
* `iota_bondOf`: `ι = ‖j_0‖²/χ = τ(j²)/τ(q²)` with the normalized traces of
  `Kpz.LaxFamily.ntr`, and `iota_bondOf_pos`: `ι > 0` (lem:lf-current).
* `chainData_of_setting`: **the measure-level part of the proof of thm:lax-family**: for every setting and every `y ≠ 0`,
  the measures `I_k`, `S_k` and the correlations `c_t(x)` of the infinite chain with bond `h`
  and charge `π_V(y)` satisfy every measure-level field of `LChain`, with `I_k(ℝ) = ι`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Kpz.Lax
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Fibre Kpz.Setting


variable {n : ℕ}

/-! ### Reindexing two sites -/

/-- `Fin n × Fin n ≃ Cfg n 2`, `(a, b) ↦ ![a, b]`. -/
def cfgEquiv (n : ℕ) : Fin n × Fin n ≃ Cfg n 2 := (finTwoArrowEquiv (Fin n)).symm

/-- A two-site operator on `ℂ^n ⊗ ℂ^n` as an operator on `Cfg n 2`. -/
def toCfg (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) : Matrix (Cfg n 2) (Cfg n 2) ℂ :=
  reindex (cfgEquiv n) (cfgEquiv n) M

lemma toCfg_apply (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) (c c' : Cfg n 2) :
    toCfg M c c' = M (c 0, c 1) (c' 0, c' 1) := by
  simp [toCfg, cfgEquiv, reindex_apply]

lemma toCfg_mul (M M' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    toCfg (M * M') = toCfg M * toCfg M' :=
  (reindexAlgEquiv ℂ ℂ (cfgEquiv n)).map_mul M M'

lemma toCfg_sub (M M' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    toCfg (M - M') = toCfg M - toCfg M' := by
  ext c c'; simp [toCfg_apply]

lemma toCfg_add (M M' : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    toCfg (M + M') = toCfg M + toCfg M' := by
  ext c c'; simp [toCfg_apply]

lemma toCfg_smul (z : ℂ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    toCfg (z • M) = z • toCfg M := by
  ext c c'; simp [toCfg_apply]

lemma toCfg_conjTranspose (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    (toCfg M)ᴴ = toCfg Mᴴ := conjTranspose_reindex _ _ M

lemma trace_toCfg (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :
    trace (toCfg M) = trace M := by
  unfold toCfg trace
  rw [reindex_apply]
  simp only [diag_apply, submatrix_apply]
  exact Equiv.sum_comp (cfgEquiv n).symm (fun i => M i i)

lemma update_zero_iff (c c' : Cfg n 2) : c' = Function.update c 0 (c' 0) ↔ c 1 = c' 1 := by
  constructor
  · intro h
    have := congrFun h 1
    rw [Function.update_of_ne (by decide)] at this
    exact this.symm
  · intro h
    funext i
    fin_cases i
    · simp
    · simp [h]

lemma update_one_iff (c c' : Cfg n 2) : c' = Function.update c 1 (c' 1) ↔ c 0 = c' 0 := by
  constructor
  · intro h
    have := congrFun h 0
    rw [Function.update_of_ne (by decide)] at this
    exact this.symm
  · intro h
    funext i
    fin_cases i
    · simp [h]
    · simp

lemma toCfg_kron_one (A : Matrix (Fin n) (Fin n) ℂ) :
    toCfg (A ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) = loc 0 A := by
  ext c c'
  rw [toCfg_apply, loc_apply]
  by_cases h : c 1 = c' 1
  · rw [if_pos ((update_zero_iff c c').2 h)]; simp [kronecker_apply, h]
  · rw [if_neg (mt (update_zero_iff c c').1 h)]; simp [kronecker_apply, one_apply, h]

lemma toCfg_one_kron (A : Matrix (Fin n) (Fin n) ℂ) :
    toCfg ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ A) = loc 1 A := by
  ext c c'
  rw [toCfg_apply, loc_apply]
  by_cases h : c 0 = c' 0
  · rw [if_pos ((update_one_iff c c').2 h)]; simp [kronecker_apply, h]
  · rw [if_neg (mt (update_one_iff c c').1 h)]; simp [kronecker_apply, one_apply, h]

/-! ### The bond and the charge of a setting -/

variable {N : ℕ}

/-- The site dimension of a setting is positive. -/
lemma neZero_of_setting (S : Setting N n) : NeZero n := ⟨by have := S.two_le; omega⟩

/-- The bond `h` of a setting as a Hermitian bond of the chain. -/
def bondOf [NeZero n] (S : Setting N n) : Bond n :=
  Bond.ofHerm (toCfg S.h) (by rw [toCfg_conjTranspose, S.h_herm])

/-- The current density `j = i[h, 1 ⊗ π_V(y)]` of lem:lf-current on `V ⊗ V`. -/
def curOf (S : Setting N n) (y : Fin N → ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Complex.I • (S.h * (1 ⊗ₖ S.V.act y) - (1 ⊗ₖ S.V.act y) * S.h)

/-- The bond of a setting conserves the charge `π_V(y)` (lem:lf-current). -/
theorem bondOf_conserves [NeZero n] (S : Setting N n) (y : Fin N → ℝ) (hy : y ≠ 0) :
    (bondOf S).Conserves (S.V.act y) := by
  have h := (lfCurrent N n S y hy).1
  have h2 := congrArg toCfg h
  rw [toCfg_mul, toCfg_mul, toCfg_add, toCfg_kron_one, toCfg_one_kron] at h2
  exact h2

/-- The two-site current of the chain is the current of lem:lf-current. -/
theorem jcur2_bondOf [NeZero n] (S : Setting N n) (y : Fin N → ℝ) :
    (bondOf S).jcur2 (S.V.act y) = toCfg (curOf S y) := by
  unfold Bond.jcur2 curOf bondOf Bond.ofHerm
  rw [toCfg_smul, toCfg_sub, toCfg_mul, toCfg_mul, toCfg_one_kron]

lemma chi_act (S : Setting N n) (y : Fin N → ℝ) :
    chi (S.V.act y) = (ntr (S.V.act y * S.V.act y)).re := by
  unfold chi ntr
  rw [Fintype.card_fin, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  ring

/-- **`ι = τ(j²)/τ(q²)`** (lem:lf-current), with the normalized traces. -/
theorem iota_bondOf [NeZero n] (S : Setting N n) (y : Fin N → ℝ) (hy : y ≠ 0) :
    (bondOf S).iota (S.V.act y) = (ntr (curOf S y * curOf S y)).re / (ntr (S.V.act y * S.V.act y)).re := by
  have hjH : (curOf S y)ᴴ = curOf S y := (lfCurrent N n S y hy).2.1
  unfold Bond.iota Bond.jsq Bond.jv
  rw [chi_act, norm_emb, nrmA_eq, div_pow, Real.sq_sqrt (by positivity), hn_sq,
    jcur2_bondOf, toCfg_conjTranspose, hjH, ← toCfg_mul, trace_toCfg]
  congr 1
  unfold ntr
  rw [Fintype.card_prod, Fintype.card_fin, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul]
  push_cast
  ring

/-- **`ι > 0`** (lem:lf-current). -/
theorem iota_bondOf_pos [NeZero n] (S : Setting N n) (y : Fin N → ℝ) (hy : y ≠ 0) :
    0 < (bondOf S).iota (S.V.act y) := by
  rw [iota_bondOf S y hy]
  exact div_pos (lfCurrent N n S y hy).2.2.2.2.2 (lfCurrent N n S y hy).2.2.2.2.1

/-- **The measure-level part of thm:lax-family** (first paragraph of its proof): for every setting of
sec:groups-axioms and every nonzero `y`, the measures `I_k = μ^𝗑_k`, `S_k = μ^e_k` and the
correlations `c_t(x)` of the infinite chain with bond `h` and charge `q = π_V(y)` satisfy every
measure-level field of `LChain`, with `I_k(ℝ) = ι = τ(j²)/χ > 0`. -/
theorem chainData_of_setting [NeZero n] (S : Setting N n) (y : Fin N → ℝ) (hy : y ≠ 0) :
    GenChainData ((bondOf S).iota (S.V.act y)) ((bondOf S).Ik (S.V.act y)) ((bondOf S).Sk (S.V.act y))
      ((bondOf S).ct (S.V.act y)) :=
  (bondOf S).chainData (bondOf_conserves S y hy) (S.V.act_herm y) (S.V.act_ne_zero S.cV_pos y hy)
    (S.V.trace_act y)

end Kpz.LaxFamily
