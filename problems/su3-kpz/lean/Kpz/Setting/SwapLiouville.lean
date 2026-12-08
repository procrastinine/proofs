import Kpz.Setting.SwapBond
import Kpz.Setting.Analytic

/-!
# The Liouvillian and the dynamics on `ℋ`

eq:K and lem:K.

* `Loc d`: the dense subspace of local vectors (`𝒜_loc ⊂ ℋ`); `dense_Loc`.
* `Kfun v`, `Kloc : Loc d →ₗ Loc d`: the Liouvillian `K A = Σ_x [P_{x,x+1}, A]` (eq:K);
  `Kfun_eq`: on `ℋ_{[a,a+r)}` it is `K_Λ` for every frame `Λ ⊇ [a-1, a+r]`; `K_emb` (eq:K in
  matrix form).
* lem:K: (i) `Kloc_symm`; (ii) `norm_Kloc_pow_le`, `‖K^n A‖ ≤ 2^n (r+n)!/r! ‖A‖` in the `ℋ` norm;
  (iv) `Kfun_Sh`, `U_Sh`; (iii) is replaced by `analytic_Kloc : AnalyticGen (Loc d) Kloc (1/2)`
  and the group `U t` it generates (no essential self-adjointness is used): `U_add`, `norm_U`,
  `U_unitary`, `adjoint_U`, `continuous_U`, `U_hasSum` (the series for `|t| < 1/4`),
  `hasDerivAt_U` (`d/dt U_t A = U_t iKA` for local `A`).
* `UΛ b L t`: the group of the finite-volume Liouvillian `K_Λ`; `tendsto_UΛ`: `U^Λ_t → U_t`
  strongly along `Λ_n = [-n, n]` (the `ℋ` form of lem:U-tau).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.Rows

variable {d : ℕ} [NeZero d]

/-! ### Local vectors -/

variable (d) in
/-- The subspace of local vectors: finite combinations of words. -/
def Loc : Submodule ℂ (Hs d) where
  carrier := {v | ∃ N : ℕ, v ∈ HL (Iv (-(N : ℤ)) (2 * N + 1))}
  add_mem' := by
    rintro v v' ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨max N N', add_mem (HL_mono (Iv_subset ?_ ?_) hN) (HL_mono (Iv_subset ?_ ?_) hN')⟩ <;>
    · have h1 := le_max_left N N'; have h2 := le_max_right N N'; push_cast; omega
  zero_mem' := ⟨0, zero_mem _⟩
  smul_mem' := fun c v ⟨N, hN⟩ => ⟨N, Submodule.smul_mem _ c hN⟩

lemma mem_Loc_of_mem {a : ℤ} {r : ℕ} {v : Hs d} (h : v ∈ HL (Iv a r)) : v ∈ Loc d :=
  ⟨a.natAbs + r, HL_mono (Iv_subset (by simp only [Nat.cast_add]; omega)
    (by simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; omega)) h⟩

lemma emb_mem_Loc (a : ℤ) (r : ℕ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : emb a r Y ∈ Loc d :=
  mem_Loc_of_mem (emb_mem a Y)

lemma single_mem_Loc (w : Word d) (c : ℂ) : (lp.single 2 w c : Hs d) ∈ Loc d := by
  refine ⟨Kpz.Setting.bd w, fun w' hw' => ?_⟩
  have hne : w' ≠ w := fun h => hw' (h ▸ suppIn_bd w le_rfl)
  rw [lp.single_apply, Pi.single_apply, if_neg hne]

/-- The local vectors are dense in `ℋ`. -/
theorem dense_Loc : Dense ((Loc d : Submodule ℂ (Hs d)) : Set (Hs d)) := by
  intro v
  have hs : HasSum (fun w => (lp.single 2 w (v w) : Hs d)) v :=
    lp.hasSum_single (by norm_num) v
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun w _ => single_mem_Loc w _

lemma Sh_mem_HL {a : ℤ} {r : ℕ} {v : Hs d} (hv : v ∈ HL (Iv a r)) (n : ℤ) :
    Sh n v ∈ HL (Iv (a + n) r) := by
  intro w hw
  rw [Sh_apply]
  apply hv
  intro hs
  apply hw
  have := suppIn_shW hs n
  rwa [shW_add, add_neg_cancel, shW_zero] at this

/-! ### The Liouvillian -/

/-! ### Analyticity -/

lemma summable_of_pow_bound {r : ℕ} {c : ℕ → ℝ} {C : ℝ} (h0 : ∀ n, 0 ≤ c n)
    (h : ∀ n, c n ≤ 2 ^ n * ((r + n).factorial / r.factorial : ℝ) * C) {t : ℝ}
    (ht : |t| < 1 / 2) : Summable fun n : ℕ => |t| ^ n / (n.factorial : ℝ) * c n := by
  have hr : ‖2 * |t|‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith
  have hs := (summable_choose_mul_geometric_of_norm_lt_one r hr).mul_left C
  refine Summable.of_nonneg_of_le (fun n => by have := h0 n; positivity) (fun n => ?_) hs
  have hC : 0 ≤ C := by
    have := (h0 0).trans (h 0)
    have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simpa [div_self h1] using this
  have e : (((n + r).choose r : ℕ) : ℝ) = (r + n).factorial / (r.factorial * n.factorial) := by
    rw [add_comm n r, Nat.cast_add_choose]
  have h1 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc |t| ^ n / (n.factorial : ℝ) * c n
      ≤ |t| ^ n / (n.factorial : ℝ) * (2 ^ n * ((r + n).factorial / r.factorial : ℝ) * C) :=
        mul_le_mul_of_nonneg_left (h n) (by positivity)
    _ = C * ((((n + r).choose r : ℕ) : ℝ) * (2 * |t|) ^ n) := by
        rw [e, mul_pow]; field_simp

/-! ### The dynamics -/

end Kpz.Setting
