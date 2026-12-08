import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The infinite-volume Hilbert space

The word basis of sec:setting. Fix `d ≥ 1`.

* **Letters.** `Lt d = Fin d × Fin d` indexes the Weyl basis `fL (p,q) = X^p Z^q` of `M_d(ℂ)`
  (`X e_j = e_{j+1}`, `Z e_j = ω^j e_j`, `ω = e^{2πi/d}`): entries
  `fL (p,q) i j = [i = j + p] ω^{qj}`. It is orthonormal for `⟨A,B⟩ = d⁻¹ Tr(A^*B)`
  (`trace_fL`) and `fL 0 = 1` (`fL_zero`), so letter `0` is the identity, as in the manuscript
  (sec:setting: `f_0 = 1`, `f_1, …` traceless).
* **Words** `Word d = ℤ →₀ Lt d` (finitely supported maps `ℤ → letters`; the support of a word
  is `w.support`).
* **The Hilbert space** `Hs d = ℓ²(Word d)`; `ew w` is the basis vector of the word `w`.
  `one = ew 0` is `1`, `tau v = v 0 = ⟨1, v⟩` is `τ`, `H0` is `ℋ_0 = 1^⊥`.
* `cproj P` is the coordinate projection onto the words satisfying `P`; `EL Λ` (`Λ ⊆ ℤ`) is the
  conditional expectation `E_Λ` (orthogonal projection onto the closed span `HL Λ = ℋ_Λ` of the
  words supported in `Λ`); `ℋ_{(-∞,c]}` is `HL (Set.Iic c)`, `ℋ_{[c,∞)}` is `HL (Set.Ici c)`.
* `Sh n` is the translation `𝖲^n` (site `x` ↦ `x + n`), a unitary (`LinearIsometryEquiv`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.dupNamespace false
set_option linter.unusedSimpArgs false

open Matrix Finset Complex
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

variable (d : ℕ) [NeZero d]

/-- Letters: indices `(p, q)` of the Weyl basis `X^p Z^q`. -/
abbrev Lt := Fin d × Fin d

/-- `ω = e^{2πi/d}`. -/
def om : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

variable {d}

lemma om_prim : IsPrimitiveRoot (om d) d := Complex.isPrimitiveRoot_exp d (NeZero.ne d)

lemma om_pow_d : om d ^ d = 1 := om_prim.pow_eq_one

lemma norm_om : ‖om d‖ = 1 := om_prim.norm'_eq_one (NeZero.ne d)

lemma star_om_mul : star (om d) * om d = 1 := by
  rw [Complex.star_def, Complex.conj_mul', norm_om]; simp

lemma om_mul_star : om d * star (om d) = 1 := by rw [mul_comm, star_om_mul]

/-- The Weyl letter `X^p Z^q`: `fL (p,q) i j = [i = j + p] ω^{q j}`. -/
def fL (a : Lt d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => if i = j + a.1 then om d ^ ((a.2 : ℕ) * (j : ℕ)) else 0

lemma fL_apply (a : Lt d) (i j : Fin d) :
    fL a i j = if i = j + a.1 then om d ^ ((a.2 : ℕ) * (j : ℕ)) else 0 := rfl

lemma fL_zero : fL (0 : Lt d) = 1 := by
  ext i j
  simp [fL_apply, Matrix.one_apply, Prod.fst_zero, Prod.snd_zero]

/-- `Σ_{j<d} ζ^j = d` if `ζ = 1` and `0` otherwise, for `ζ^d = 1`. -/
lemma geom_fin (ζ : ℂ) (hζ : ζ ^ d = 1) :
    ∑ j : Fin d, ζ ^ (j : ℕ) = if ζ = 1 then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ζ ^ j) d]
  split_ifs with h
  · subst h; simp
  · rw [geom_sum_eq h, hζ, sub_self, zero_div]

lemma star_pow_mul_pow_eq_one_iff (a b : Fin d) :
    star (om d) ^ (a : ℕ) * om d ^ (b : ℕ) = 1 ↔ a = b := by
  constructor
  · intro h
    have h2 : om d ^ (b : ℕ) = om d ^ (a : ℕ) := by
      calc om d ^ (b : ℕ) = (om d ^ (a : ℕ) * star (om d) ^ (a : ℕ)) * om d ^ (b : ℕ) := by
            rw [← mul_pow, om_mul_star, one_pow, one_mul]
        _ = om d ^ (a : ℕ) * (star (om d) ^ (a : ℕ) * om d ^ (b : ℕ)) := by ring
        _ = om d ^ (a : ℕ) := by rw [h, mul_one]
    exact (Fin.ext (om_prim.pow_inj b.isLt a.isLt h2)).symm
  · rintro rfl; rw [← mul_pow, star_om_mul, one_pow]

/-- Orthonormality of the Weyl letters: `Tr(fL a^* fL b) = d δ_{ab}`. -/
lemma trace_fL (a b : Lt d) : trace ((fL a)ᴴ * fL b) = if a = b then (d : ℂ) else 0 := by
  have e : trace ((fL a)ᴴ * fL b)
      = if a.1 = b.1 then ∑ j : Fin d, (star (om d) ^ (a.2 : ℕ) * om d ^ (b.2 : ℕ)) ^ (j : ℕ)
        else 0 := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, fL_apply]
    split_ifs with h1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (j + a.1)]
      · rw [if_pos rfl, if_pos (by rw [h1]), star_pow, mul_pow, ← pow_mul, ← pow_mul]
      · intro k _ hk; rw [if_neg hk]; simp
      · simp
    · refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_)
      by_cases hk : k = j + a.1
      · have hk2 : ¬ k = j + b.1 := by
          intro hk'; apply h1; rw [hk] at hk'; exact add_left_cancel hk'
        rw [if_neg hk2]; simp
      · rw [if_neg hk]; simp
  rw [e]
  have hζ : (star (om d) ^ (a.2 : ℕ) * om d ^ (b.2 : ℕ)) ^ d = 1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (a.2 : ℕ), mul_comm (b.2 : ℕ), pow_mul, pow_mul,
      ← star_pow, om_pow_d]; simp
  rw [geom_fin _ hζ]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, if_pos ((star_pow_mul_pow_eq_one_iff _ _).2 rfl)]
  · rw [if_neg hab]
    split_ifs with h1 h2
    · exact absurd (Prod.ext h1 ((star_pow_mul_pow_eq_one_iff _ _).1 h2)) hab
    · rfl
    · rfl

lemma trace_fL_self (a : Lt d) : trace ((fL a)ᴴ * fL a) = (d : ℂ) := by
  rw [trace_fL, if_pos rfl]

lemma trace_fL_ne {a b : Lt d} (h : a ≠ b) : trace ((fL a)ᴴ * fL b) = 0 := by
  rw [trace_fL, if_neg h]

/-- The non-identity letters are traceless. -/
lemma trace_fL_of_ne {a : Lt d} (h : a ≠ 0) : trace (fL a) = 0 := by
  have := trace_fL_ne (Ne.symm h)
  rwa [fL_zero, conjTranspose_one, Matrix.one_mul] at this

variable (d)

/-- Words: finitely supported maps `ℤ → letters` (letter `0` = identity). -/
abbrev Word := ℤ →₀ Lt d

/-- The Hilbert space `ℋ = ℓ²(words)` (sec:setting). -/
abbrev Hs := lp (fun _ : Word d => ℂ) 2

variable {d}

/-- The basis vector of the word `w`. -/
def ew (w : Word d) : Hs d := lp.single 2 w (1 : ℂ)

lemma ew_apply (w w' : Word d) : (ew w : Word d → ℂ) w' = if w' = w then 1 else 0 := by
  unfold ew; rw [lp.single_apply, Pi.single_apply]

lemma inner_ew_left (w : Word d) (v : Hs d) : ⟪ew w, v⟫_ℂ = v w := by
  unfold ew; rw [lp.inner_single_left]; simp

lemma inner_ew_right (w : Word d) (v : Hs d) : ⟪v, ew w⟫_ℂ = conj (v w) := by
  rw [← inner_conj_symm, inner_ew_left]

lemma inner_ew_ew (w w' : Word d) : ⟪ew w, ew w'⟫_ℂ = if w = w' then 1 else 0 := by
  rw [inner_ew_left, ew_apply]

lemma norm_ew (w : Word d) : ‖ew w‖ = 1 := by
  unfold ew
  rw [lp.norm_single (by norm_num)]; simp

/-! ### Norms in `ℓ²` -/

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma rpow_two_eq (x : ℝ) : x ^ (2 : ENNReal).toReal = x ^ 2 := by
  rw [two_toReal, Real.rpow_two]

/-- A function with bounded finite sums of squares is in `ℓ²`. -/
lemma memℓp2 (f : Word d → ℂ) (C : ℝ) (h : ∀ s : Finset (Word d), ∑ w ∈ s, ‖f w‖ ^ 2 ≤ C) :
    Memℓp f 2 := by
  refine memℓp_gen' (C := C) fun s => ?_
  simp_rw [rpow_two_eq]; exact h s

lemma sum_le_norm_sq (v : Hs d) (s : Finset (Word d)) : ∑ w ∈ s, ‖v w‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have := lp.sum_rpow_le_norm_rpow (by rw [two_toReal]; norm_num) v s
  simp_rw [rpow_two_eq] at this; exact this

lemma norm_le_of_sums (v : Hs d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset (Word d), ∑ w ∈ s, ‖v w‖ ^ 2 ≤ C ^ 2) : ‖v‖ ≤ C := by
  refine lp.norm_le_of_forall_sum_le (by rw [two_toReal]; norm_num) hC fun s => ?_
  simp_rw [rpow_two_eq]; exact h s

lemma norm_sq_eq_tsum (v : Hs d) : ‖v‖ ^ 2 = ∑' w, ‖v w‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by rw [two_toReal]; norm_num) v
  simp_rw [rpow_two_eq] at this; exact this

lemma summable_sq (v : Hs d) : Summable fun w => ‖v w‖ ^ 2 := by
  have := (lp.memℓp v).summable (by rw [two_toReal]; norm_num)
  simp_rw [rpow_two_eq] at this; exact this

/-- `‖v‖² ≤ C²` from a bound on the finite sums, in squared form. -/
lemma norm_sq_le_of_sums (v : Hs d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset (Word d), ∑ w ∈ s, ‖v w‖ ^ 2 ≤ C) : ‖v‖ ^ 2 ≤ C := by
  have := norm_le_of_sums v (Real.sqrt_nonneg C) fun s => by rw [Real.sq_sqrt hC]; exact h s
  calc ‖v‖ ^ 2 ≤ Real.sqrt C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = C := Real.sq_sqrt hC

/-- Two vectors with the same coefficients are equal. -/
lemma ext_coef {v v' : Hs d} (h : ∀ w, v w = v' w) : v = v' := lp.ext (funext h)

/-! ### Coordinate projections and conditional expectations -/

open Classical in
/-- The coordinate projection onto the words satisfying `P`. -/
def cproj (P : Word d → Prop) : Hs d →L[ℂ] Hs d :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun w => if P w then v w else 0, by
        refine memℓp2 _ (‖v‖ ^ 2) fun s => le_trans (Finset.sum_le_sum fun w _ => ?_)
          (sum_le_norm_sq v s)
        split_ifs <;> simp⟩
      map_add' := fun v v' => by
        refine ext_coef fun w => ?_
        show (if P w then (v + v') w else 0) = (if P w then v w else 0) + (if P w then v' w else 0)
        split_ifs <;> simp
      map_smul' := fun c v => by
        refine ext_coef fun w => ?_
        show (if P w then (c • v) w else 0) = c • (if P w then v w else 0)
        split_ifs <;> simp }
    1 (fun v => by
      rw [one_mul]
      refine norm_le_of_sums _ (norm_nonneg v) fun s => le_trans (Finset.sum_le_sum fun w _ => ?_)
        (sum_le_norm_sq v s)
      show ‖(if P w then v w else 0)‖ ^ 2 ≤ ‖v w‖ ^ 2
      split_ifs <;> simp)

lemma cproj_apply (P : Word d → Prop) (v : Hs d) (w : Word d) [Decidable (P w)] :
    (cproj P v : Word d → ℂ) w = if P w then v w else 0 := by
  unfold cproj
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  show (@ite _ (P w) (Classical.propDecidable _) (v w) 0) = _
  congr 1

lemma cproj_apply_pos {P : Word d → Prop} (v : Hs d) {w : Word d} (h : P w) :
    (cproj P v : Word d → ℂ) w = v w := by
  classical rw [cproj_apply, if_pos h]

lemma cproj_apply_neg {P : Word d → Prop} (v : Hs d) {w : Word d} (h : ¬ P w) :
    (cproj P v : Word d → ℂ) w = 0 := by
  classical rw [cproj_apply, if_neg h]

/-- `w` is supported in `Λ`. -/
def SuppIn (Λ : Set ℤ) (w : Word d) : Prop := (w.support : Set ℤ) ⊆ Λ

/-- The conditional expectation `E_Λ` (sec:setting): the orthogonal projection onto the words
supported in `Λ`. -/
def EL (Λ : Set ℤ) : Hs d →L[ℂ] Hs d := cproj (SuppIn Λ)

/-- `ℋ_Λ`: the closed span of the words supported in `Λ` (sec:setting). -/
def HL (Λ : Set ℤ) : Submodule ℂ (Hs d) where
  carrier := {v | ∀ w, ¬ SuppIn Λ w → v w = 0}
  add_mem' {v v'} hv hv' w hw := by
    show (v + v') w = 0; rw [lp.coeFn_add, Pi.add_apply, hv w hw, hv' w hw, add_zero]
  zero_mem' w _ := rfl
  smul_mem' c v hv w hw := by
    show (c • v) w = 0; rw [lp.coeFn_smul, Pi.smul_apply, hv w hw, smul_zero]

lemma mem_HL {Λ : Set ℤ} {v : Hs d} : v ∈ HL Λ ↔ ∀ w, ¬ SuppIn Λ w → v w = 0 := Iff.rfl

lemma EL_mem (Λ : Set ℤ) (v : Hs d) : EL Λ v ∈ HL Λ := fun _ hw => cproj_apply_neg v hw

lemma EL_of_mem {Λ : Set ℤ} {v : Hs d} (hv : v ∈ HL Λ) : EL Λ v = v := by
  unfold EL
  refine ext_coef fun w => ?_
  by_cases h : SuppIn Λ w
  · exact cproj_apply_pos v h
  · rw [cproj_apply_neg v h, hv w h]

lemma EL_EL (Λ : Set ℤ) (v : Hs d) : EL Λ (EL Λ v) = EL Λ v := EL_of_mem (EL_mem Λ v)

lemma isClosed_HL (Λ : Set ℤ) : IsClosed ((HL (d := d) Λ : Submodule ℂ (Hs d)) : Set (Hs d)) := by
  have : ((HL (d := d) Λ : Submodule ℂ (Hs d)) : Set (Hs d)) = ⋂ w ∈ {w : Word d | ¬ SuppIn Λ w},
      {v : Hs d | (v : Word d → ℂ) w = 0} := by
    ext v; simp [mem_HL]
  rw [this]
  refine isClosed_biInter fun w _ => ?_
  have hc : Continuous fun v : Hs d => (v : Word d → ℂ) w := by
    have : (fun v : Hs d => (v : Word d → ℂ) w) = fun v => ⟪ew w, v⟫_ℂ := by
      funext v; rw [inner_ew_left]
    rw [this]; exact continuous_const.inner continuous_id
  exact isClosed_eq hc continuous_const

/-- Inner products restrict to the words of `P` when one side vanishes off them. -/
lemma inner_eq_sum (v v' : Hs d) (s : Finset (Word d)) (hs : ∀ w, w ∉ s → v w = 0) :
    ⟪v, v'⟫_ℂ = ∑ w ∈ s, conj (v w) * v' w := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [RCLike.inner_apply, mul_comm]
  · intro w hw; rw [hs w hw, RCLike.inner_apply]; simp

/-- `⟨v, v'⟩ = 0` if the coefficients of `v` and `v'` have disjoint supports. -/
lemma inner_eq_zero_of (v v' : Hs d) (h : ∀ w, v w = 0 ∨ v' w = 0) : ⟪v, v'⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun w => ?_).trans tsum_zero
  rcases h w with h | h <;> simp [RCLike.inner_apply, h]

/-! ### `1`, `τ`, `ℋ_0` -/

/-- The vector `1` (the empty word). -/
def one : Hs d := ew 0

/-- `τ(v) = ⟨1, v⟩`, the coefficient of the empty word. -/
def tau (v : Hs d) : ℂ := v 0

lemma tau_eq_inner (v : Hs d) : tau v = ⟪one, v⟫_ℂ := by rw [one, inner_ew_left]; rfl

/-- `ℋ_0 = 1^⊥` (sec:setting). -/
def H0 : Submodule ℂ (Hs d) where
  carrier := {v | (v : Word d → ℂ) 0 = 0}
  add_mem' {v v'} hv hv' := by
    show (v + v') 0 = 0; rw [lp.coeFn_add, Pi.add_apply]; simp_all
  zero_mem' := rfl
  smul_mem' c v hv := by
    show (c • v) 0 = 0; rw [lp.coeFn_smul, Pi.smul_apply]; simp_all

lemma mem_H0 {v : Hs d} : v ∈ H0 ↔ (v : Word d → ℂ) 0 = 0 := Iff.rfl

/-- `v` has no one-site part at `x` (sec:setting): it is orthogonal to every word whose support is
`{x}`. -/
def NoOneSite (x : ℤ) (v : Hs d) : Prop := ∀ a : Lt d, a ≠ 0 → (v : Word d → ℂ) (Finsupp.single x a) = 0

/-! ### Translations -/

/-- The translated word: `(shW n w)(x) = w(x - n)`. -/
def shW (n : ℤ) (w : Word d) : Word d := Finsupp.equivMapDomain (Equiv.addRight n) w

lemma shW_apply (n : ℤ) (w : Word d) (x : ℤ) : shW n w x = w (x - n) := by
  simp [shW, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

lemma shW_add (m n : ℤ) (w : Word d) : shW m (shW n w) = shW (m + n) w := by
  refine Finsupp.ext fun x => ?_
  rw [shW_apply, shW_apply, shW_apply]; congr 1; ring

lemma shW_zero (w : Word d) : shW 0 w = w := by
  refine Finsupp.ext fun x => ?_
  rw [shW_apply, sub_zero]

/-- Translation of words as an equivalence. -/
def shE (n : ℤ) : Word d ≃ Word d where
  toFun := shW n
  invFun := shW (-n)
  left_inv w := by rw [shW_add, neg_add_cancel, shW_zero]
  right_inv w := by rw [shW_add, add_neg_cancel, shW_zero]

lemma support_shW (n : ℤ) (w : Word d) : ((shW n w).support : Set ℤ) = (· + n) '' w.support := by
  ext x
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, shW_apply, Set.mem_image]
  constructor
  · intro h; exact ⟨x - n, h, by ring⟩
  · rintro ⟨y, hy, rfl⟩; simpa using hy

/-- Coefficients reindexed by an equivalence of words. -/
def reixF (e : Word d ≃ Word d) (v : Hs d) : Hs d :=
  ⟨fun w => v (e w), by
    refine memℓp_gen ?_
    simp_rw [rpow_two_eq]
    exact (e.summable_iff (f := fun w => ‖v w‖ ^ 2)).2 (summable_sq v)⟩

lemma reixF_apply (e : Word d ≃ Word d) (v : Hs d) (w : Word d) :
    (reixF e v : Word d → ℂ) w = v (e w) := rfl

lemma norm_reixF (e : Word d ≃ Word d) (v : Hs d) : ‖reixF e v‖ = ‖v‖ := by
  have h : ‖reixF e v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact e.tsum_eq (fun w => ‖v w‖ ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- Reindexing coefficients by an equivalence of words is an isometry of `ℓ²`. -/
def reix (e : Word d ≃ Word d) : Hs d ≃ₗᵢ[ℂ] Hs d where
  toFun := reixF e
  invFun := reixF e.symm
  map_add' v v' := ext_coef fun w => rfl
  map_smul' c v := ext_coef fun w => rfl
  left_inv v := ext_coef fun w => by simp [reixF_apply]
  right_inv v := ext_coef fun w => by simp [reixF_apply]
  norm_map' := norm_reixF e

lemma reix_apply (e : Word d ≃ Word d) (v : Hs d) (w : Word d) :
    (reix e v : Word d → ℂ) w = v (e w) := rfl

/-- The translation `𝖲^n` (site `x ↦ x + n`, sec:setting): `𝖲^n e_w = e_{shW n w}`. -/
def Sh (n : ℤ) : Hs d ≃ₗᵢ[ℂ] Hs d := reix (shE (-n))

lemma Sh_apply (n : ℤ) (v : Hs d) (w : Word d) : (Sh n v : Word d → ℂ) w = v (shW (-n) w) := rfl

lemma Sh_ew (n : ℤ) (w : Word d) : Sh n (ew w) = ew (shW n w) := by
  refine ext_coef fun w' => ?_
  rw [Sh_apply, ew_apply, ew_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h, shW_add, add_neg_cancel, shW_zero]
  · intro h; rw [h, shW_add, neg_add_cancel, shW_zero]

lemma Sh_add (m n : ℤ) (v : Hs d) : Sh m (Sh n v) = Sh (m + n) v := by
  refine ext_coef fun w => ?_
  rw [Sh_apply, Sh_apply, Sh_apply, shW_add, neg_add, add_comm (-n)]

lemma Sh_zero (v : Hs d) : Sh 0 v = v := by
  refine ext_coef fun w => ?_
  rw [Sh_apply, neg_zero, shW_zero]

/-- The interval `[a, a+r-1]` as a set. -/
def Iv (a : ℤ) (r : ℕ) : Set ℤ := {x | a ≤ x ∧ x < a + r}

lemma SuppIn.mono {Λ Λ' : Set ℤ} {w : Word d} (hw : SuppIn Λ w) (h : Λ ⊆ Λ') : SuppIn Λ' w :=
  hw.trans h

lemma HL_mono {Λ Λ' : Set ℤ} (h : Λ ⊆ Λ') : HL (d := d) Λ ≤ HL Λ' :=
  fun _ hv w hw => hv w fun h' => hw (h'.mono h)

lemma inner_Sh (n : ℤ) (x v : Hs d) : ⟪x, Sh n v⟫_ℂ = ⟪Sh (-n) x, v⟫_ℂ := by
  rw [← (Sh n).inner_map_map (Sh (-n) x) v, Sh_add, add_neg_cancel, Sh_zero]

end Kpz.Setting
