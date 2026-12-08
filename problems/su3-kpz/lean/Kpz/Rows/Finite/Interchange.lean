import Kpz.Lax.Lax
import Mathlib.LinearAlgebra.Lagrange

/-!
# `Kpz.Rows.Finite`: the interchange relation (lem:interchange)

Abstract setting: a `ℂ`-algebra `A` with two auxiliary representations `LA : GlRel A d s`,
`LB : GlRel A d t` and one site `U : MU A (Fin d)`, mutually commuting (`IcPair`).

* `icCas g = Σ_ab g_ab g_ba` (the Casimir), `icOm g h = Σ_ab g_ab h_ba`;
  `Ω = icOm G^A G^B = ½(C_tot - C_A - C_B)` (`cas_tot`), `X_A + X_B = icOm (G^A+G^B) e`.
* `XA_XB`: `[X_A, X_B] = [Ω, X_A]` (proof of lem:interchange).
* Polynomial calculus in a noncommutative algebra (`aeval_mul_eig`, `aeval_mul_congr`,
  `commute_aeval`) and the spectral projections `spP S ω x j = basis_j(x)` (Lagrange basis).
* Pieri's rule (ext:pieri) enters only through the two hypotheses `hP1`, `hP2` of `PieriPair`
  (stated with Casimirs; the concrete version on `Sym^s ⊗ Sym^t` is `PieriRule` in
  `Kpz/Rows/Finite/Commute.lean`).
* `rll`: `𝖱(δ)(u+iZ_A)(v+iZ_B) = (v+iZ_B)(u+iZ_A)𝖱(δ)` for `u - v = 2δ` (eq:RLL), and
  `RdI_unitary`.
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Kpz.Rows.Finite

open Kpz.Lax

/-! ### Polynomial calculus in a noncommutative algebra -/

section Poly

variable {A : Type*} [Ring A] [Algebra ℂ A]

lemma aeval_mul_eig {x N : A} {μ : ℂ} (h : x * N = μ • N) (p : ℂ[X]) :
    aeval x p * N = p.eval μ • N := by
  have hp : ∀ n : ℕ, x ^ n * N = μ ^ n • N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, h, smul_smul, ← pow_succ]
  rw [aeval_eq_sum_range, Finset.sum_mul, eval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, hp, smul_smul]

lemma mul_aeval_eig {x N : A} {μ : ℂ} (h : N * x = μ • N) (p : ℂ[X]) :
    N * aeval x p = p.eval μ • N := by
  have hp : ∀ n : ℕ, N * x ^ n = μ ^ n • N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, h, smul_smul, ← pow_succ]
  rw [aeval_eq_sum_range, Finset.mul_sum, eval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, hp, smul_smul]

lemma aeval_mul_congr {x x' N : A} (hc : Commute x x') (h : x * N = x' * N) (p : ℂ[X]) :
    aeval x p * N = aeval x' p * N := by
  have hp : ∀ n : ℕ, x ^ n * N = x' ^ n * N := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, h, ← mul_assoc, (hc.pow_left n).eq, mul_assoc, ih, ← mul_assoc,
        ← pow_succ']
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, hp]

lemma commute_aeval {x y : A} (h : Commute y x) (p : ℂ[X]) : Commute y (aeval x p) := by
  rw [aeval_eq_sum_range]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

lemma aeval_lin (x : A) (b c : ℂ) (p : ℂ[X]) :
    aeval (c • (1 : A) + b • x) p = aeval x (p.comp (C c + C b * X)) := by
  rw [aeval_comp]
  congr 1
  simp [Algebra.smul_def]

end Poly

/-! ### Spectral projections -/

section Spec

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- `P_j = basis_j(x)`, the Lagrange basis polynomial at the nodes `ω` evaluated at `x`. -/
def spP (S : Finset ℕ) (ω : ℕ → ℂ) (x : A) (j : ℕ) : A := aeval x (Lagrange.basis S ω j)

/-- The minimal-polynomial hypothesis: `x` is annihilated by `Π_{k∈S}(X - ω_k)`, `ω` injective. -/
structure Spec (S : Finset ℕ) (ω : ℕ → ℂ) (x : A) : Prop where
  inj : Set.InjOn ω S
  ne : S.Nonempty
  nod : aeval x (Lagrange.nodal S ω) = 0

variable {S : Finset ℕ} {ω : ℕ → ℂ} {x : A}

lemma basis_eq_C_mul {j : ℕ} (hj : j ∈ S) :
    Lagrange.basis S ω j = C (Lagrange.nodalWeight S ω j) * Lagrange.nodal (S.erase j) ω := by
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hj, ← Lagrange.nodal_erase_eq_nodal_div hj]

lemma Spec.erase_eig (hx : Spec S ω x) {j : ℕ} (hj : j ∈ S) :
    x * aeval x (Lagrange.nodal (S.erase j) ω) = ω j • aeval x (Lagrange.nodal (S.erase j) ω) := by
  have h2 := congrArg (aeval x) (Lagrange.nodal_eq_mul_nodal_erase (v := ω) hj)
  rw [hx.nod, map_mul, map_sub, aeval_X, aeval_C, sub_mul] at h2
  rw [Algebra.smul_def]
  exact (sub_eq_zero.mp h2.symm)

lemma Spec.eig (hx : Spec S ω x) {j : ℕ} (hj : j ∈ S) : x * spP S ω x j = ω j • spP S ω x j := by
  unfold spP
  rw [basis_eq_C_mul hj, map_mul, aeval_C, ← mul_assoc, ← Algebra.commutes, mul_assoc,
    hx.erase_eig hj, mul_smul_comm]

lemma commute_spP {y : A} (h : Commute y x) (S : Finset ℕ) (ω : ℕ → ℂ) (j : ℕ) :
    Commute y (spP S ω x j) := commute_aeval h _

lemma Spec.eig' (hx : Spec S ω x) {j : ℕ} (hj : j ∈ S) : spP S ω x j * x = ω j • spP S ω x j := by
  rw [← (commute_spP (Commute.refl x) S ω j).eq, hx.eig hj]

lemma Spec.sum (hx : Spec S ω x) : ∑ j ∈ S, spP S ω x j = 1 := by
  unfold spP
  rw [← map_sum, Lagrange.sum_basis hx.inj hx.ne, map_one]

lemma Spec.mul (hx : Spec S ω x) {j l : ℕ} (hl : l ∈ S) :
    spP S ω x j * spP S ω x l = if j = l then spP S ω x l else 0 := by
  rw [spP, aeval_mul_eig (hx.eig hl)]
  split_ifs with h
  · subst h; rw [Lagrange.eval_basis_self hx.inj hl, one_smul]
  · rw [Lagrange.eval_basis_of_ne h hl, zero_smul]

lemma Spec.aeval_mul (hx : Spec S ω x) {l : ℕ} (hl : l ∈ S) (p : ℂ[X]) :
    aeval x p * spP S ω x l = p.eval (ω l) • spP S ω x l := aeval_mul_eig (hx.eig hl) p

lemma Spec.decomp (hx : Spec S ω x) (Y : A) :
    Y = ∑ j ∈ S, ∑ l ∈ S, spP S ω x j * Y * spP S ω x l := by
  conv_lhs => rw [← one_mul Y, ← mul_one (1 * Y), ← hx.sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

end Spec

/-! ### Casimirs and the two-representation algebra -/

section Gl

variable {A : Type*} [Ring A] [Algebra ℂ A] {d : ℕ}

/-- The Casimir `Σ_ab g_ab g_ba`. -/
def icCas (g : Fin d → Fin d → A) : A := ∑ a, ∑ b, g a b * g b a

/-- `Σ_ab g_ab h_ba`; `Ω = icOm G^A G^B`. -/
def icOm (g h : Fin d → Fin d → A) : A := ∑ a, ∑ b, g a b * h b a

lemma icOm_swap {g h : Fin d → Fin d → A} (hc : ∀ a b c e, Commute (g a b) (h c e)) :
    icOm h g = icOm g h := by
  unfold icOm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => (hc x y y x).eq.symm

lemma icCas_add {g h : Fin d → Fin d → A} (hc : ∀ a b c e, Commute (g a b) (h c e)) :
    icCas (g + h) = icCas g + icCas h + (2 : ℂ) • icOm g h := by
  have e1 : icCas (g + h) = icCas g + icCas h + (icOm g h + icOm h g) := by
    unfold icCas icOm
    simp only [Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  rw [e1, icOm_swap hc, two_smul]

lemma icCas_gl {s : ℕ} (L : GlRel A d s) :
    icCas L.g = ((s : ℂ) * ((s : ℂ) + d - 1)) • (1 : A) := by
  unfold icCas
  simp_rw [L.quad]
  rw [← Finset.smul_sum, L.tr, smul_smul, mul_comm]

lemma icCas_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g : Fin d → Fin d → A) :
    f (icCas g) = icCas (fun a b => f (g a b)) := by
  simp [icCas, map_sum, map_mul]

lemma icOm_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (g h : Fin d → Fin d → A) :
    f (icOm g h) = icOm (fun a b => f (g a b)) (fun a b => f (h a b)) := by
  simp [icOm, map_sum, map_mul]

lemma icOm_blk (U : MU A (Fin d)) (g : Fin d → Fin d → A) :
    icOm g U.E = U.blk (fun x y => g y x) := by
  unfold icOm MU.blk
  rw [Finset.sum_comm]

lemma icCas_E (U : MU A (Fin d)) : icCas U.E = (d : ℂ) • (1 : A) := by
  unfold icCas; rw [U.sum_E_E, Fintype.card_fin]

variable {s t : ℕ}

/-- Two auxiliary representations and one site, mutually commuting. -/
structure IcPair (LA : GlRel A d s) (LB : GlRel A d t) (U : MU A (Fin d)) : Prop where
  cA : CommU LA U
  cB : CommU LB U
  cAB : ∀ a b c e, Commute (LA.g a b) (LB.g c e)

variable {LA : GlRel A d s} {LB : GlRel A d t} {U : MU A (Fin d)}

lemma IcPair.swap (P : IcPair LA LB U) : IcPair LB LA U :=
  ⟨P.cB, P.cA, fun a b c e => (P.cAB c e a b).symm⟩

lemma IcPair.commE (P : IcPair LA LB U) (a b c e : Fin d) :
    Commute ((LA.g + LB.g) a b) (U.E c e) :=
  Commute.add_left (P.cA a b c e : Commute _ _) (P.cB a b c e)

lemma IcPair.comm_Om (P : IcPair LA LB U) : U.Comm (icOm LA.g LB.g) :=
  U.comm_sum _ fun a _ => U.comm_sum _ fun b _ => U.comm_mul (P.cA a b) (P.cB b a)

/-- `Ω G^A_zx - G^A_zx Ω = Σ_a G^A_ax G^B_za - Σ_b G^A_zb G^B_bx`. -/
lemma IcPair.comm_Om_g (P : IcPair LA LB U) (z x : Fin d) :
    icOm LA.g LB.g * LA.g z x - LA.g z x * icOm LA.g LB.g
      = ∑ a, LA.g a x * LB.g z a - ∑ b, LA.g z b * LB.g b x := by
  unfold icOm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have h1 : ∀ a, (∑ b, LA.g a b * LB.g b a) * LA.g z x - LA.g z x * ∑ b, LA.g a b * LB.g b a
      = ∑ b, (LA.g a b * LA.g z x - LA.g z x * LA.g a b) * LB.g b a := by
    intro a
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [sub_mul, mul_assoc]
    rw [← (P.cAB z x b a).eq]
  simp_rw [h1, LA.comm, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  congr 1
  · simp
  · rw [Finset.sum_comm]
    simp

/-- `[X_A, X_B] = [Ω, X_A]` (proof of lem:interchange). -/
lemma IcPair.XA_XB (P : IcPair LA LB U) :
    Xop LA U * Xop LB U - Xop LB U * Xop LA U
      = icOm LA.g LB.g * Xop LA U - Xop LA U * icOm LA.g LB.g := by
  have e1 : Xop LA U * Xop LB U = U.blk (fun x z => ∑ y, LA.g y x * LB.g z y) := by
    unfold Xop; rw [U.blk_mul (commF_gT P.cB)]
  have e2 : Xop LB U * Xop LA U = U.blk (fun x z => ∑ y, LB.g y x * LA.g z y) := by
    unfold Xop; rw [U.blk_mul (commF_gT P.cA)]
  have e3 : icOm LA.g LB.g * Xop LA U = U.blk (fun x y => icOm LA.g LB.g * LA.g y x) := by
    unfold Xop; rw [U.mul_blk]
  have e4 : Xop LA U * icOm LA.g LB.g = U.blk (fun x y => LA.g y x * icOm LA.g LB.g) := by
    unfold Xop; rw [U.blk_mul_right P.comm_Om]
  rw [e1, e2, e3, e4, ← U.blk_sub, ← U.blk_sub]
  congr 1
  funext x z
  simp only [Pi.sub_apply]
  rw [P.comm_Om_g z x]
  congr 1
  exact Finset.sum_congr rfl fun y _ => (P.cAB z y y x).eq.symm

lemma IcPair.XB_XA (P : IcPair LA LB U) :
    Xop LB U * Xop LA U - Xop LA U * Xop LB U
      = icOm LA.g LB.g * Xop LB U - Xop LB U * icOm LA.g LB.g := by
  rw [P.swap.XA_XB, icOm_swap P.swap.cAB]

/-- `X_A + X_B = Σ_ab (G^A+G^B)_ab e_ba`. -/
lemma Xab_eq : Xop LA U + Xop LB U = icOm (LA.g + LB.g) U.E := by
  rw [icOm_blk]; unfold Xop; rw [← U.blk_add]; rfl

lemma IcPair.comm_Om_Xab (P : IcPair LA LB U) :
    Commute (icOm LA.g LB.g) (Xop LA U + Xop LB U) := by
  have h1 := P.XA_XB
  have h2 := P.XB_XA
  show icOm LA.g LB.g * (Xop LA U + Xop LB U) = (Xop LA U + Xop LB U) * icOm LA.g LB.g
  rw [← sub_eq_zero]
  have : icOm LA.g LB.g * (Xop LA U + Xop LB U) - (Xop LA U + Xop LB U) * icOm LA.g LB.g
      = (icOm LA.g LB.g * Xop LA U - Xop LA U * icOm LA.g LB.g)
        + (icOm LA.g LB.g * Xop LB U - Xop LB U * icOm LA.g LB.g) := by noncomm_ring
  rw [this, ← h1, ← h2]
  noncomm_ring

end Gl

/-! ### Casimir values of the Pieri summands (ext:pieri) -/

section PieriShapes

/-- `Σ_i μ_i(μ_i + d + 1 - 2i)` for `μ = (a, b, c)`: the Casimir on `V_μ` (ext:pieri). -/
def casV (d a b c : ℕ) : ℂ :=
  (a : ℂ) * ((a : ℂ) + d - 1) + (b : ℂ) * ((b : ℂ) + d - 3) + (c : ℂ) * ((c : ℂ) + d - 5)

/-- The labels `j = 0, …, min(s,t)` of the summands `V_{(s+t-j,j)}` of `Sym^s ⊗ Sym^t`. -/
def icS (s t : ℕ) : Finset ℕ := range (min s t + 1)

/-- `Π_{k∈T} (X - C_{(n-k,k)})`. -/
def nodP (d n : ℕ) (T : Finset ℕ) : ℂ[X] := ∏ k ∈ T, (X - C (casV d (n - k) k 0))

/-- `Π_ν (X - C_ν)` over `ν = (n-l+1,l), (n-l,l+1), (n-l,l,1)`: the shapes obtained from
`(n-l,l)` by adding one box (some of them may be absent; extra factors only weaken `hP2`). -/
def boxP (d n l : ℕ) : ℂ[X] :=
  (X - C (casV d (n - l + 1) l 0)) * (X - C (casV d (n - l) (l + 1) 0))
    * (X - C (casV d (n - l) l 1))

/-- `Π_ν (X - c(ν))` over the contents `n-l, l-1, -2` of the added boxes. -/
def qcP (n l : ℕ) : ℂ[X] := (X - C ((n : ℂ) - l)) * (X - C ((l : ℂ) - 1)) * (X + C 2)

/-- `ω_k = st - k(s+t+1-k)`: `2ω_k = C_{(s+t-k,k)} - C_{(s)} - C_{(t)}`. -/
def omZ (s t k : ℕ) : ℤ := (s : ℤ) * t - k * ((s : ℤ) + t + 1 - k)

/-- `ω_k` in `ℂ`. -/
def omC (s t k : ℕ) : ℂ := (omZ s t k : ℂ)

lemma mem_icS {s t j : ℕ} : j ∈ icS s t ↔ j ≤ s ∧ j ≤ t := by
  simp [icS, Nat.lt_succ_iff]

lemma two_le_of_mem {s t j : ℕ} (h : j ∈ icS s t) : 2 * j ≤ s + t := by
  rw [mem_icS] at h; omega

lemma casV_node {d s t k : ℕ} (hk : k ≤ s + t) :
    casV d (s + t - k) k 0
      = ((s : ℂ) * ((s : ℂ) + d - 1) + (t : ℂ) * ((t : ℂ) + d - 1)) + 2 * omC s t k := by
  unfold casV omC omZ
  rw [Nat.cast_sub hk]; push_cast; ring

lemma omC_inj (s t : ℕ) : Set.InjOn (omC s t) (icS s t) := by
  intro j hj l hl h
  have hj' := two_le_of_mem hj
  have hl' := two_le_of_mem hl
  unfold omC at h
  have h2 : omZ s t j = omZ s t l := by exact_mod_cast h
  unfold omZ at h2
  have h3 : ((j : ℤ) - l) * ((s : ℤ) + t + 1 - j - l) = 0 := by linear_combination -h2
  rcases mul_eq_zero.mp h3 with h4 | h4 <;> omega

lemma omC_succ (s t k : ℕ) : omC s t (k + 1) - omC s t k = -(((s : ℂ) + t) - 2 * k) := by
  unfold omC omZ; push_cast; ring

lemma lin_factor (c c1 r : ℂ) (h : c1 = c + 2 * r) : C c + C 2 * X - C c1 = C 2 * (X - C r) := by
  rw [h, C_add, C_mul]; ring

lemma nodP_comp {d s t : ℕ} {T : Finset ℕ} (hT : ∀ k ∈ T, k ≤ s + t) :
    (nodP d (s + t) T).comp
        (C ((s : ℂ) * ((s : ℂ) + d - 1) + (t : ℂ) * ((t : ℂ) + d - 1)) + C 2 * X)
      = C ((2 : ℂ) ^ T.card) * Lagrange.nodal T (omC s t) := by
  unfold nodP
  rw [Polynomial.prod_comp, Lagrange.nodal_eq, map_pow, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [sub_comp, X_comp, C_comp]
  exact lin_factor _ _ _ (casV_node (hT k hk))

lemma boxP_comp {d n l : ℕ} (hl : l ≤ n) :
    (boxP d n l).comp (C (casV d (n - l) l 0 + d) + C 2 * X) = C 8 * qcP n l := by
  unfold boxP qcP
  simp only [mul_comp, sub_comp, X_comp, C_comp]
  rw [lin_factor _ _ ((n : ℂ) - l), lin_factor _ _ ((l : ℂ) - 1), lin_factor _ _ (-2)]
  · rw [show (8 : ℂ) = 2 * 2 * 2 by norm_num, C_mul, C_mul, map_neg]; ring
  all_goals simp only [casV, Nat.cast_add, Nat.cast_sub hl, Nat.cast_one, Nat.cast_zero]; ring

lemma sel_arith_real {n j l x : ℝ} (hj0 : 0 ≤ j) (hl0 : 0 ≤ l) (hj : 2 * j ≤ n) (hl : 2 * l ≤ n)
    (hx : x = (j * (n + 1 - j) - l * (n + 1 - l)) / 2 + (n - 2) / 2)
    (h1 : (x - (n - j)) * (x - (j - 1)) * (x + 2) = 0)
    (h2 : ((n - 2 - x) - (n - l)) * ((n - 2 - x) - (l - 1)) * ((n - 2 - x) + 2) = 0) :
    j = l ∨ j = l + 1 ∨ l = j + 1 := by
  have hq1 : 0 ≤ l * (n + 1 - l) := mul_nonneg hl0 (by linarith)
  have hq2 : 0 ≤ j * (n + 1 - j) := mul_nonneg hj0 (by linarith)
  rcases mul_eq_zero.mp h1 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h1 | h1 <;> rcases mul_eq_zero.mp h2 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h2 | h2
      · exfalso; linarith
      · right; left; linarith
    · exfalso
      have : j = 0 := by linarith
      subst this
      nlinarith
    · rcases mul_eq_zero.mp h2 with h2 | h2
      · right; right; linarith
      · left; linarith
    · exfalso; linarith
  · rcases mul_eq_zero.mp h2 with h2 | h2
    · rcases mul_eq_zero.mp h2 with h2 | h2
      · exfalso
        have : l = 0 := by linarith
        subst this
        nlinarith
      · exfalso; linarith
    · exfalso; linarith

/-- The arithmetic of the selection rule: the eigenvalue `ξ` of `X_A + X_B` on the left of
`P_j Z_A P_l` must be a content for `(n-j,j)`, the one on the right a content for `(n-l,l)`;
this forces `|j - l| ≤ 1`. -/
lemma sel_arith {s t j l : ℕ} (hj : 2 * j ≤ s + t) (hl : 2 * l ≤ s + t)
    (h1 : (qcP (s + t) j).eval
      (-((omC s t j - omC s t l) / 2) + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) = 0)
    (h2 : (qcP (s + t) l).eval
      ((omC s t j - omC s t l) / 2 + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) = 0) :
    j = l ∨ j = l + 1 ∨ l = j + 1 := by
  set n : ℝ := (s : ℝ) + t with hn
  set x : ℝ := ((j : ℝ) * (n + 1 - j) - l * (n + 1 - l)) / 2 + (n - 2) / 2 with hx
  have key : ∀ z : ℝ, (z : ℂ) = 0 → z = 0 := fun z h => by exact_mod_cast h
  have e1 : (((x - (n - j)) * (x - (j - 1)) * (x + 2) : ℝ) : ℂ)
      = (qcP (s + t) j).eval
        (-((omC s t j - omC s t l) / 2) + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) := by
    simp only [qcP, omC, omZ, eval_mul, eval_sub, eval_add, eval_X, eval_C, hx, hn]
    push_cast; ring
  have e2 : ((((n - 2 - x) - (n - l)) * ((n - 2 - x) - (l - 1)) * ((n - 2 - x) + 2) : ℝ) : ℂ)
      = (qcP (s + t) l).eval
        ((omC s t j - omC s t l) / 2 + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) := by
    simp only [qcP, omC, omZ, eval_mul, eval_sub, eval_add, eval_X, eval_C, hx, hn]
    push_cast; ring
  rw [h1] at e1
  rw [h2] at e2
  have hj' : 2 * (j : ℝ) ≤ n := by rw [hn]; exact_mod_cast hj
  have hl' : 2 * (l : ℝ) ≤ n := by rw [hn]; exact_mod_cast hl
  rcases sel_arith_real (Nat.cast_nonneg j) (Nat.cast_nonneg l) hj' hl' hx (key _ e1) (key _ e2)
    with h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; exact_mod_cast h

end PieriShapes

/-! ### The Pieri pair of lem:interchange and the selection rule -/

section PieriPairSec

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s t : ℕ}

/-- The hypotheses of lem:interchange in an abstract algebra: the commutation relations, and
the two consequences of Pieri's rule (ext:pieri) used by the proof:
* `hP1`: the total Casimir of `Aux ⊗ B` is annihilated by `Π_j (X - C_{(s+t-j,j)})`;
* `hP2`: on the range of `Π_{k ≠ l} (C_tot - C_{(s+t-k,k)})` (the summand `V_{(s+t-l,l)}`),
  the total Casimir of `Aux ⊗ B ⊗ site` is annihilated by `Π_ν (X - C_ν)` over the shapes
  `ν` obtained from `(s+t-l, l)` by adding one box. -/
structure PieriPair (LA : GlRel A d s) (LB : GlRel A d t) (U : MU A (Fin d)) : Prop
    extends IcPair LA LB U where
  hP1 : aeval (icCas (LA.g + LB.g)) (nodP d (s + t) (icS s t)) = 0
  hP2 : ∀ l ∈ icS s t, aeval (icCas (LA.g + LB.g + U.E)) (boxP d (s + t) l)
      * aeval (icCas (LA.g + LB.g)) (nodP d (s + t) ((icS s t).erase l)) = 0

variable {LA : GlRel A d s} {LB : GlRel A d t} {U : MU A (Fin d)}

/-- `C_tot = C_A + C_B + 2Ω` with `C_A = s(s+d-1)`, `C_B = t(t+d-1)`. -/
lemma cas_tot' (hc : ∀ a b c e, Commute (LA.g a b) (LB.g c e)) :
    icCas (LA.g + LB.g) = ((s : ℂ) * ((s : ℂ) + d - 1) + (t : ℂ) * ((t : ℂ) + d - 1)) • (1 : A)
      + (2 : ℂ) • icOm LA.g LB.g := by
  rw [icCas_add hc, icCas_gl, icCas_gl, add_smul]

lemma cas_tot (P : IcPair LA LB U) :
    icCas (LA.g + LB.g) = ((s : ℂ) * ((s : ℂ) + d - 1) + (t : ℂ) * ((t : ℂ) + d - 1)) • (1 : A)
      + (2 : ℂ) • icOm LA.g LB.g := cas_tot' P.cAB

/-- From `hP1`: `Ω` satisfies `Π_j (Ω - ω_j) = 0`, with distinct `ω_j`. -/
lemma spec_of (hc : ∀ a b c e, Commute (LA.g a b) (LB.g c e))
    (hP1 : aeval (icCas (LA.g + LB.g)) (nodP d (s + t) (icS s t)) = 0) :
    Spec (icS s t) (omC s t) (icOm LA.g LB.g) where
  inj := omC_inj s t
  ne := ⟨0, by simp [icS]⟩
  nod := by
    have h := hP1
    have hT : ∀ k ∈ icS s t, k ≤ s + t := fun k hk => by have := two_le_of_mem hk; omega
    rw [cas_tot' hc, aeval_lin, nodP_comp hT, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
    exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ two_ne_zero)

lemma PieriPair.spec (H : PieriPair LA LB U) : Spec (icS s t) (omC s t) (icOm LA.g LB.g) :=
  spec_of H.cAB H.hP1

local notation "𝐏" => spP (icS s t) (omC s t) (icOm LA.g LB.g)

/-- On `V_{(s+t-l,l)} ⊗ ℂ^d`, `X_A + X_B` is annihilated by `Π_ν (X - c(ν))`. -/
lemma PieriPair.qc (H : PieriPair LA LB U) {l : ℕ} (hl : l ∈ icS s t) :
    aeval (Xop LA U + Xop LB U) (qcP (s + t) l) * 𝐏 l = 0 := by
  have hS := H.spec
  have hln : 2 * l ≤ s + t := two_le_of_mem hl
  set Om := icOm LA.g LB.g with hOm
  set c := ((s : ℂ) * ((s : ℂ) + d - 1) + (t : ℂ) * ((t : ℂ) + d - 1)) with hc
  set N := aeval Om (Lagrange.nodal ((icS s t).erase l) (omC s t)) with hN
  set Xs := Xop LA U + Xop LB U with hXs
  have hNe : Om * N = omC s t l • N := hS.erase_eig hl
  have h2 := H.hP2 l hl
  have hT : ∀ k ∈ (icS s t).erase l, k ≤ s + t := fun k hk => by
    have := two_le_of_mem (Finset.mem_of_mem_erase hk); omega
  rw [cas_tot H.toIcPair, aeval_lin, nodP_comp hT, map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm] at h2
  have h3 : aeval (icCas (LA.g + LB.g + U.E)) (boxP d (s + t) l) * N = 0 :=
    (smul_eq_zero.mp h2).resolve_left (pow_ne_zero _ two_ne_zero)
  have hC3 : icCas (LA.g + LB.g + U.E)
      = (c + d) • (1 : A) + (2 : ℂ) • Om + (2 : ℂ) • Xs := by
    rw [icCas_add H.commE, cas_tot H.toIcPair, icCas_E, hXs, Xab_eq]
    module
  set c' := casV d (s + t - l) l 0 + d with hc'
  have hc'' : c' = c + 2 * omC s t l + d := by rw [hc', casV_node (by omega)]
  have hOX : Commute Om Xs := H.comm_Om_Xab
  have hcomm : Commute (icCas (LA.g + LB.g + U.E)) (c' • (1 : A) + (2 : ℂ) • Xs) := by
    rw [hC3]
    refine Commute.add_left (Commute.add_left ?_ ?_) ?_
    · exact (Commute.one_left _).smul_left _
    · exact (Commute.add_right ((Commute.one_right _).smul_right _)
        (hOX.smul_right _)).smul_left _
    · exact (Commute.add_right ((Commute.one_right _).smul_right _)
        ((Commute.refl _).smul_right _)).smul_left _
  have hxN : icCas (LA.g + LB.g + U.E) * N = (c' • (1 : A) + (2 : ℂ) • Xs) * N := by
    rw [hC3, hc'']
    simp only [add_mul, smul_mul_assoc, one_mul, hNe]
    module
  rw [aeval_mul_congr hcomm hxN, aeval_lin, boxP_comp (by omega), map_mul, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc] at h3
  have h4 : aeval Xs (qcP (s + t) l) * N = 0 :=
    (smul_eq_zero.mp h3).resolve_left (by norm_num)
  unfold spP
  rw [basis_eq_C_mul hl, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, mul_smul_comm, ← hN, h4, smul_zero]

lemma sand_right {x y z Y : A} (h : Commute y z) : x * Y * y * z = x * (Y * z) * y := by
  rw [mul_assoc, h.eq, ← mul_assoc, mul_assoc x]

lemma sand_left {x y z Y : A} (h : Commute z x) : z * (x * Y * y) = x * (z * Y) * y := by
  calc z * (x * Y * y) = z * x * Y * y := by simp only [mul_assoc]
    _ = x * z * Y * y := by rw [h.eq]
    _ = x * (z * Y) * y := by simp only [mul_assoc]

lemma Zsum_eq : Zop LA U + Zop LB U
    = (Xop LA U + Xop LB U) - (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2) • (1 : A) := by
  unfold Zop; module

lemma IcPair.comm_Om_Sg (P : IcPair LA LB U) :
    Commute (icOm LA.g LB.g) (Zop LA U + Zop LB U) := by
  rw [Zsum_eq]
  exact P.comm_Om_Xab.sub_right ((Commute.one_right _).smul_right _)

/-- `[Z_A, Σ] = [Ω, Z_A]` with `Σ = Z_A + Z_B`. -/
lemma IcPair.F1 (P : IcPair LA LB U) :
    Zop LA U * (Zop LA U + Zop LB U) - (Zop LA U + Zop LB U) * Zop LA U
      = icOm LA.g LB.g * Zop LA U - Zop LA U * icOm LA.g LB.g := by
  have h1 : Zop LA U * (Zop LA U + Zop LB U) - (Zop LA U + Zop LB U) * Zop LA U
      = Xop LA U * Xop LB U - Xop LB U * Xop LA U := by
    unfold Zop
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have h2 := Z_comm (L := LA) (U := U) (icOm LA.g LB.g)
  rw [h1, P.XA_XB, ← neg_sub (Zop LA U * icOm LA.g LB.g), h2, neg_sub]

/-- `{Z_A, Σ} = Σ² + (W_0^A - W_0^B)`. -/
lemma IcPair.F2 (P : IcPair LA LB U) :
    Zop LA U * (Zop LA U + Zop LB U) + (Zop LA U + Zop LB U) * Zop LA U
      = (Zop LA U + Zop LB U) * (Zop LA U + Zop LB U)
        + (((W0 s : ℝ) : ℂ) - ((W0 t : ℝ) : ℂ)) • (1 : A) := by
  have e : Zop LA U * (Zop LA U + Zop LB U) + (Zop LA U + Zop LB U) * Zop LA U
      = (Zop LA U + Zop LB U) * (Zop LA U + Zop LB U)
        + (Zop LA U * Zop LA U - Zop LB U * Zop LB U) := by noncomm_ring
  rw [e, Z_mul_Z P.cA, Z_mul_Z P.cB, sub_smul]

/-- `D = P_j Z_A P_l` (`j ≠ l`) satisfies `DΣ = h D`, `ΣD = -h D` with `h = (ω_j - ω_l)/2`. -/
lemma PieriPair.blockD (H : PieriPair LA LB U) {j l : ℕ} (hj : j ∈ icS s t) (hl : l ∈ icS s t)
    (hjl : j ≠ l) :
    𝐏 j * Zop LA U * 𝐏 l * (Zop LA U + Zop LB U)
        = ((omC s t j - omC s t l) / 2) • (𝐏 j * Zop LA U * 𝐏 l) ∧
      (Zop LA U + Zop LB U) * (𝐏 j * Zop LA U * 𝐏 l)
        = (-((omC s t j - omC s t l) / 2)) • (𝐏 j * Zop LA U * 𝐏 l) := by
  have hS := H.spec
  set Om := icOm LA.g LB.g with hOm
  set ZA := Zop LA U
  set Sg := Zop LA U + Zop LB U with hSg
  set D := 𝐏 j * ZA * 𝐏 l with hD
  have hPS : ∀ k, Commute (𝐏 k) Sg := fun k => (commute_spP H.comm_Om_Sg.symm _ _ k).symm
  have a1 : D * Sg = 𝐏 j * (ZA * Sg) * 𝐏 l := sand_right (hPS l)
  have a2 : Sg * D = 𝐏 j * (Sg * ZA) * 𝐏 l := sand_left (hPS j).symm
  have b1 : 𝐏 j * (Om * ZA) * 𝐏 l = omC s t j • D := by
    rw [← mul_assoc, hS.eig' hj, smul_mul_assoc, smul_mul_assoc]
  have b2 : 𝐏 j * (ZA * Om) * 𝐏 l = omC s t l • D := by
    rw [← mul_assoc, mul_assoc _ Om, hS.eig hl, mul_smul_comm]
  have e1 : D * Sg - Sg * D = (omC s t j - omC s t l) • D := by
    rw [a1, a2, ← sub_mul, ← mul_sub, H.F1, mul_sub, sub_mul, b1, b2, sub_smul]
  have hY : Commute (𝐏 j) (Sg * Sg + (((W0 s : ℝ) : ℂ) - ((W0 t : ℝ) : ℂ)) • (1 : A)) :=
    ((hPS j).mul_right (hPS j)).add_right ((Commute.one_right _).smul_right _)
  have e2 : D * Sg + Sg * D = 0 := by
    rw [a1, a2, ← add_mul, ← mul_add, H.F2, ← hSg, hY.eq, mul_assoc, hS.mul hl, if_neg hjl, mul_zero]
  constructor
  · have : D * Sg = (1 / 2 : ℂ) • ((D * Sg - Sg * D) + (D * Sg + Sg * D)) := by module
    rw [this, e1, e2, add_zero, smul_smul]
    congr 1; ring
  · have : Sg * D = (1 / 2 : ℂ) • ((D * Sg + Sg * D) - (D * Sg - Sg * D)) := by module
    rw [this, e1, e2, zero_sub, smul_neg, smul_smul, ← neg_smul]
    congr 1; ring

/-- The selection rule `P_j Z_A P_l = 0` for `|j - l| ≥ 2` (from ext:pieri via `hP2`). -/
lemma PieriPair.sel (H : PieriPair LA LB U) {j l : ℕ} (hj : j ∈ icS s t) (hl : l ∈ icS s t)
    (h0 : j ≠ l) (h1 : j ≠ l + 1) (h2 : l ≠ j + 1) : 𝐏 j * Zop LA U * 𝐏 l = 0 := by
  have hS := H.spec
  obtain ⟨hDS, hSD⟩ := H.blockD hj hl h0
  set Om := icOm LA.g LB.g with hOm
  set D := 𝐏 j * Zop LA U * 𝐏 l with hD
  set Xs := Xop LA U + Xop LB U with hXs
  have hX : Xs = (Zop LA U + Zop LB U) + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2) • (1 : A) := by
    rw [Zsum_eq, hXs, sub_add_cancel]
  have hXD : Xs * D = (-((omC s t j - omC s t l) / 2) + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) • D := by
    rw [hX, add_mul, hSD, smul_mul_assoc, one_mul]; module
  have hDX : D * Xs = ((omC s t j - omC s t l) / 2 + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) • D := by
    rw [hX, mul_add, hDS, mul_smul_comm, mul_one]; module
  have q1 : (qcP (s + t) j).eval (-((omC s t j - omC s t l) / 2) + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) • D = 0 := by
    rw [← aeval_mul_eig hXD, hD, ← mul_assoc, ← mul_assoc, H.qc hj, zero_mul, zero_mul]
  have hPX : Commute (𝐏 l) (aeval Xs (qcP (s + t) l)) :=
    commute_aeval (commute_spP H.comm_Om_Xab.symm _ _ l).symm _
  have q2 : (qcP (s + t) l).eval ((omC s t j - omC s t l) / 2 + (((s : ℂ) - 1) / 2 + ((t : ℂ) - 1) / 2)) • D = 0 := by
    rw [← mul_aeval_eig hDX, hD, mul_assoc, hPX.eq, H.qc hl, mul_zero]
  by_contra hD0
  have e1 := (smul_eq_zero.mp q1).resolve_right hD0
  have e2 := (smul_eq_zero.mp q2).resolve_right hD0
  rcases sel_arith (two_le_of_mem hj) (two_le_of_mem hl) e1 e2 with h | h | h
  · exact h0 h
  · exact h1 h
  · exact h2 h

end PieriPairSec

/-! ### The R-matrix `𝖱(δ)` and eq:RLL -/

section RLL

/-- `e_m = (n + 2 - 2m)/4`. -/
def eIc (n m : ℕ) : ℝ := ((n : ℝ) + 2 - 2 * m) / 4

/-- `ρ_j(δ) = Π_{m=1}^j (iδ + e_m)/(iδ - e_m)` (`ρ_0 = 1`). -/
def rhoI (n : ℕ) (δ : ℝ) (j : ℕ) : ℂ :=
  ∏ m ∈ Finset.Icc 1 j, (Complex.I * δ + eIc n m) / (Complex.I * δ - eIc n m)

lemma Idelta_ne {n m : ℕ} (h : 2 * m < n + 2) (δ : ℝ) :
    Complex.I * δ - eIc n m ≠ 0 ∧ Complex.I * δ + eIc n m ≠ 0 := by
  have he : 0 < eIc n m := by
    unfold eIc
    have : (2 * m : ℝ) < n + 2 := by exact_mod_cast h
    linarith
  constructor
  · intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  · intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith

lemma rho_succ {n k : ℕ} (h : 2 * (k + 1) < n + 2) (δ : ℝ) :
    rhoI n δ (k + 1) * (Complex.I * δ - eIc n (k + 1))
      = rhoI n δ k * (Complex.I * δ + eIc n (k + 1)) := by
  unfold rhoI
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), mul_assoc,
    div_mul_cancel₀ _ (Idelta_ne h δ).1]

/-- The R-matrix `𝖱(δ) = Σ_j ρ_j(δ) P_j`. -/
def RdI {A : Type*} [Ring A] [Algebra ℂ A] (S : Finset ℕ) (ω : ℕ → ℂ) (x : A) (n : ℕ) (δ : ℝ) :
    A := ∑ j ∈ S, rhoI n δ j • spP S ω x j

variable {A : Type*} [Ring A] [Algebra ℂ A] {d s t : ℕ}
variable {LA : GlRel A d s} {LB : GlRel A d t} {U : MU A (Fin d)}

local notation "𝐏" => spP (icS s t) (omC s t) (icOm LA.g LB.g)

lemma RdI_mul_spP {S : Finset ℕ} {ω : ℕ → ℂ} {x : A} (hx : Spec S ω x) (n : ℕ) (δ : ℝ) {l : ℕ}
    (hl : l ∈ S) : RdI S ω x n δ * spP S ω x l = rhoI n δ l • spP S ω x l := by
  unfold RdI
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc, hx.mul hl, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' S l, if_pos hl]

lemma spP_mul_RdI {S : Finset ℕ} {ω : ℕ → ℂ} {x : A} (hx : Spec S ω x) (n : ℕ) (δ : ℝ) {j : ℕ}
    (hj : j ∈ S) : spP S ω x j * RdI S ω x n δ = rhoI n δ j • spP S ω x j := by
  unfold RdI
  rw [Finset.mul_sum]
  have : ∀ k ∈ S, spP S ω x j * (rhoI n δ k • spP S ω x k)
      = if k = j then rhoI n δ j • spP S ω x j else 0 := by
    intro k hk
    rw [mul_smul_comm, hx.mul hk]
    by_cases h : k = j
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, smul_zero]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' S j, if_pos hj]

lemma lin_prod (a b : ℂ) (Y Y' : A) :
    (a • (1 : A) + Complex.I • Y) * (b • (1 : A) + Complex.I • Y')
      = (a * b) • (1 : A) + (a * Complex.I) • Y' + (Complex.I * b) • Y
        + (Complex.I * Complex.I) • (Y * Y') := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
  abel

lemma sand_lin (x y : A) (a b c e : ℂ) (Y Y' W : A) :
    x * (a • (1 : A) + b • Y + c • Y' + e • W) * y
      = a • (x * y) + b • (x * Y * y) + c • (x * Y' * y) + e • (x * W * y) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]

/-- Off-diagonal blocks (`j ≠ l`) of `(u+iZ_A)(v+iZ_B)` and `(v+iZ_B)(u+iZ_A)`. -/
lemma PieriPair.block_off (H : PieriPair LA LB U) {j l : ℕ} (hj : j ∈ icS s t) (hl : l ∈ icS s t)
    (hjl : j ≠ l) (u v : ℂ) :
    𝐏 j * ((u • (1 : A) + Complex.I • Zop LA U) * (v • (1 : A) + Complex.I • Zop LB U)) * 𝐏 l
        = (Complex.I * (v - u) - (omC s t j - omC s t l) / 2) • (𝐏 j * Zop LA U * 𝐏 l) ∧
      𝐏 j * ((v • (1 : A) + Complex.I • Zop LB U) * (u • (1 : A) + Complex.I • Zop LA U)) * 𝐏 l
        = (Complex.I * (v - u) + (omC s t j - omC s t l) / 2) • (𝐏 j * Zop LA U * 𝐏 l) := by
  have hS := H.spec
  obtain ⟨hDS, hSD⟩ := H.blockD hj hl hjl
  set ZA := Zop LA U with hZA
  set ZB := Zop LB U with hZB
  set Sg := ZA + ZB with hSg
  set D := 𝐏 j * ZA * 𝐏 l with hD
  have hPS : ∀ k, Commute (𝐏 k) Sg := fun k => (commute_spP H.comm_Om_Sg.symm _ _ k).symm
  have hPP : 𝐏 j * 𝐏 l = 0 := by rw [hS.mul hl, if_neg hjl]
  have hB : 𝐏 j * ZB * 𝐏 l = -D := by
    have : ZB = Sg - ZA := by rw [hSg]; abel
    rw [this, mul_sub, sub_mul, (hPS j).eq, mul_assoc Sg, hPP, mul_zero, zero_sub]
  have hAA := Z_mul_Z H.cA
  have hAB : 𝐏 j * (ZA * ZB) * 𝐏 l = D * Sg := by
    have : ZA * ZB = ZA * Sg - ((W0 s : ℝ) : ℂ) • (1 : A) := by
      rw [← hAA, hSg, mul_add]; abel
    rw [this, mul_sub, sub_mul, ← sand_right (hPS l), mul_smul_comm, smul_mul_assoc, mul_one,
      hPP, smul_zero, sub_zero]
  have hBA : 𝐏 j * (ZB * ZA) * 𝐏 l = Sg * D := by
    have : ZB * ZA = Sg * ZA - ((W0 s : ℝ) : ℂ) • (1 : A) := by
      rw [← hAA, hSg, add_mul]; abel
    rw [this, mul_sub, sub_mul, ← sand_left (hPS j).symm, mul_smul_comm, smul_mul_assoc, mul_one,
      hPP, smul_zero, sub_zero]
  constructor
  · rw [lin_prod, sand_lin, hPP, hB, hAB, hDS, Complex.I_mul_I]
    module
  · rw [lin_prod, sand_lin, hPP, hB, hBA, hSD, Complex.I_mul_I]
    module

/-- Diagonal blocks agree. -/
lemma PieriPair.block_diag (H : PieriPair LA LB U) {j : ℕ} (hj : j ∈ icS s t) (u v : ℂ) :
    𝐏 j * ((u • (1 : A) + Complex.I • Zop LA U) * (v • (1 : A) + Complex.I • Zop LB U)) * 𝐏 j
      = 𝐏 j * ((v • (1 : A) + Complex.I • Zop LB U) * (u • (1 : A) + Complex.I • Zop LA U)) * 𝐏 j
    := by
  have hS := H.spec
  rw [← sub_eq_zero, ← sub_mul, ← mul_sub, lin_prod, lin_prod]
  have e : (u * v) • (1 : A) + (u * Complex.I) • Zop LB U + (Complex.I * v) • Zop LA U
        + (Complex.I * Complex.I) • (Zop LA U * Zop LB U)
      - ((v * u) • (1 : A) + (v * Complex.I) • Zop LA U + (Complex.I * u) • Zop LB U
        + (Complex.I * Complex.I) • (Zop LB U * Zop LA U))
      = (Complex.I * Complex.I) • (icOm LA.g LB.g * Zop LA U - Zop LA U * icOm LA.g LB.g) := by
    rw [← H.F1]
    simp only [mul_add, add_mul]
    rw [mul_comm u v, mul_comm u Complex.I, mul_comm Complex.I v]
    module
  have b1 : 𝐏 j * (icOm LA.g LB.g * Zop LA U) * 𝐏 j = omC s t j • (𝐏 j * Zop LA U * 𝐏 j) := by
    rw [← mul_assoc, hS.eig' hj, smul_mul_assoc, smul_mul_assoc]
  have b2 : 𝐏 j * (Zop LA U * icOm LA.g LB.g) * 𝐏 j = omC s t j • (𝐏 j * Zop LA U * 𝐏 j) := by
    rw [← mul_assoc, mul_assoc _ (icOm LA.g LB.g), hS.eig hj, mul_smul_comm]
  rw [e, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, b1, b2, sub_self, smul_zero]

/-- **lem:interchange**, eq:RLL: `𝖱(δ)(u+iZ_A)(v+iZ_B) = (v+iZ_B)(u+iZ_A)𝖱(δ)` for `u - v = 2δ`. -/
theorem PieriPair.rll (H : PieriPair LA LB U) (u v δ : ℝ) (huv : u - v = 2 * δ) :
    RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ
        * (((u : ℂ) • (1 : A) + Complex.I • Zop LA U) * ((v : ℂ) • (1 : A) + Complex.I • Zop LB U))
      = ((v : ℂ) • (1 : A) + Complex.I • Zop LB U) * ((u : ℂ) • (1 : A) + Complex.I • Zop LA U)
        * RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ := by
  have hS := H.spec
  set R := RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ with hR
  set M := ((u : ℂ) • (1 : A) + Complex.I • Zop LA U) * ((v : ℂ) • (1 : A) + Complex.I • Zop LB U)
    with hM
  set M' := ((v : ℂ) • (1 : A) + Complex.I • Zop LB U) * ((u : ℂ) • (1 : A) + Complex.I • Zop LA U)
    with hM'
  have hvu : Complex.I * ((v : ℂ) - u) = -2 * (Complex.I * δ) := by
    have : (v : ℂ) - u = -2 * δ := by
      have h2 : (v : ℝ) - u = -2 * δ := by linarith
      exact_mod_cast h2
    rw [this]; ring
  rw [← sub_eq_zero, hS.decomp (R * M - M' * R)]
  refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => ?_
  have t1 : 𝐏 j * (R * M) * 𝐏 l = rhoI (s + t) δ j • (𝐏 j * M * 𝐏 l) := by
    rw [← mul_assoc (𝐏 j) R M, spP_mul_RdI hS _ _ hj, smul_mul_assoc, smul_mul_assoc]
  have t2 : 𝐏 j * (M' * R) * 𝐏 l = rhoI (s + t) δ l • (𝐏 j * M' * 𝐏 l) := by
    rw [← mul_assoc (𝐏 j) M' R, mul_assoc (𝐏 j * M') R, RdI_mul_spP hS _ _ hl, mul_smul_comm]
  rw [mul_sub, sub_mul, t1, t2]
  by_cases hjl : j = l
  · subst hjl
    rw [hM, hM', H.block_diag hj, sub_self]
  obtain ⟨b1, b2⟩ := H.block_off hj hl hjl (u : ℂ) v
  rw [hM, hM', b1, b2, smul_smul, smul_smul, ← sub_smul]
  have hjn := two_le_of_mem hj
  have hln := two_le_of_mem hl
  by_cases ha : j = l + 1
  · subst ha
    have hr := rho_succ (n := s + t) (k := l) (by omega) δ
    have hh : (omC s t (l + 1) - omC s t l) / 2 = -2 * (eIc (s + t) (l + 1) : ℂ) := by
      rw [omC_succ]; unfold eIc; push_cast; ring
    rw [hvu, hh]
    have : rhoI (s + t) δ (l + 1) * (-2 * (Complex.I * δ) - -2 * (eIc (s + t) (l + 1) : ℂ))
        - rhoI (s + t) δ l * (-2 * (Complex.I * δ) + -2 * (eIc (s + t) (l + 1) : ℂ)) = 0 := by
      linear_combination (-2 : ℂ) * hr
    rw [this, zero_smul]
  by_cases hb : l = j + 1
  · subst hb
    have hr := rho_succ (n := s + t) (k := j) (by omega) δ
    have hh : (omC s t j - omC s t (j + 1)) / 2 = 2 * (eIc (s + t) (j + 1) : ℂ) := by
      rw [← neg_sub, omC_succ]; unfold eIc; push_cast; ring
    rw [hvu, hh]
    have : rhoI (s + t) δ j * (-2 * (Complex.I * δ) - 2 * (eIc (s + t) (j + 1) : ℂ))
        - rhoI (s + t) δ (j + 1) * (-2 * (Complex.I * δ) + 2 * (eIc (s + t) (j + 1) : ℂ)) = 0 := by
      linear_combination (2 : ℂ) * hr
    rw [this, zero_smul]
  rw [H.sel hj hl hjl ha hb, smul_zero]

/-- eq:RLL for the Lax operators: `𝖱(δ) R_A(u) R_B(v) = R_B(v) R_A(u) 𝖱(δ)` for `u - v = 2δ`. -/
theorem PieriPair.rll_R (H : PieriPair LA LB U) (u v δ : ℝ) (huv : u - v = 2 * δ) :
    RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ * (Rop LA U u * Rop LB U v)
      = Rop LB U v * Rop LA U u * RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ := by
  unfold Rop
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc, H.rll u v δ huv,
    mul_comm (((Real.sqrt (Kpz.Wu t v))⁻¹ : ℝ) : ℂ)]

/-- At `δ = 0`: `ρ_j(0) = (-1)^j`. -/
lemma rhoI_zero {n j : ℕ} (hj : 2 * j ≤ n) : rhoI n 0 j = (-1) ^ j := by
  unfold rhoI
  have : ∀ m ∈ Finset.Icc 1 j, (Complex.I * ((0 : ℝ) : ℂ) + eIc n m) / (Complex.I * ((0 : ℝ) : ℂ) - eIc n m)
      = -1 := by
    intro m hm
    have hm' : 2 * m < n + 2 := by rw [Finset.mem_Icc] at hm; omega
    have h1 := (Idelta_ne hm' 0).1
    rw [Complex.ofReal_zero, mul_zero, zero_sub] at h1 ⊢
    rw [zero_add, div_neg, div_self (neg_ne_zero.mp h1)]
  rw [Finset.prod_congr rfl this, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- **lem:interchange**, the case `δ = 0`: `𝖱 = Σ_j (-1)^j P_j` is an involution. -/
theorem PieriPair.RdI_zero (H : PieriPair LA LB U) :
    RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) 0
        = ∑ j ∈ icS s t, ((-1 : ℂ) ^ j) • 𝐏 j ∧
      RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) 0
        * RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) 0 = 1 := by
  have hS := H.spec
  constructor
  · unfold RdI
    exact Finset.sum_congr rfl fun j hj => by rw [rhoI_zero (two_le_of_mem hj)]
  · nth_rw 2 [RdI]
    rw [Finset.mul_sum, ← hS.sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_smul_comm, RdI_mul_spP hS _ _ hj, smul_smul, rhoI_zero (two_le_of_mem hj), ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

end RLL

/-! ### Unitarity of `𝖱(δ)` -/

section Unitary

lemma star_rho_mul {n j : ℕ} (hj : 2 * j ≤ n) (δ : ℝ) : star (rhoI n δ j) * rhoI n δ j = 1 := by
  unfold rhoI
  rw [Complex.star_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun m hm => ?_
  have hm' : 2 * m < n + 2 := by rw [Finset.mem_Icc] at hm; omega
  obtain ⟨h1, h2⟩ := Idelta_ne hm' δ
  rw [map_div₀, map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal,
    div_mul_div_comm, div_eq_one_iff_eq]
  · ring
  · refine mul_ne_zero ?_ h1
    have : -Complex.I * δ - eIc n m = -(Complex.I * δ + eIc n m) := by ring
    rw [this]; exact neg_ne_zero.mpr h2

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] {d s t : ℕ}
variable {LA : GlRel A d s} {LB : GlRel A d t} {U : MU A (Fin d)}

local notation "𝐏" => spP (icS s t) (omC s t) (icOm LA.g LB.g)

lemma star_icOm (hc : ∀ a b c e, Commute (LA.g a b) (LB.g c e)) (hA : StarG LA) (hB : StarG LB) :
    star (icOm LA.g LB.g) = icOm LA.g LB.g := by
  have hA' : ∀ a b, star (LA.g a b) = LA.g b a := hA
  have hB' : ∀ a b, star (LB.g a b) = LB.g b a := hB
  have := icOm_swap hc
  unfold icOm at this ⊢
  simp only [star_sum, star_mul, hA', hB']
  rw [← this, Finset.sum_comm]

/-- The spectral projections are self-adjoint. -/
lemma star_spP (hc : ∀ a b c e, Commute (LA.g a b) (LB.g c e))
    (hS : Spec (icS s t) (omC s t) (icOm LA.g LB.g)) (hA : StarG LA) (hB : StarG LB) {j : ℕ}
    (hj : j ∈ icS s t) : star (𝐏 j) = 𝐏 j := by
  have hO := star_icOm hc hA hB
  have hω : ∀ k, star (omC s t k) = omC s t k := fun k => by unfold omC; exact star_intCast _
  have s1 : star (𝐏 j) * icOm LA.g LB.g = omC s t j • star (𝐏 j) := by
    have := congrArg star (hS.eig hj)
    rwa [star_mul, star_smul, hO, hω] at this
  have s2 : ∀ l ∈ icS s t, l ≠ j → star (𝐏 j) * 𝐏 l = 0 := by
    intro l hl hlj
    have e1 : star (𝐏 j) * icOm LA.g LB.g * 𝐏 l = omC s t j • (star (𝐏 j) * 𝐏 l) := by
      rw [s1, smul_mul_assoc]
    have e2 : star (𝐏 j) * icOm LA.g LB.g * 𝐏 l = omC s t l • (star (𝐏 j) * 𝐏 l) := by
      rw [mul_assoc, hS.eig hl, mul_smul_comm]
    have e3 : (omC s t j - omC s t l) • (star (𝐏 j) * 𝐏 l) = 0 := by
      rw [sub_smul, ← e1, ← e2, sub_self]
    refine (smul_eq_zero.mp e3).resolve_left ?_
    exact sub_ne_zero.mpr (fun h => hlj (omC_inj s t hl hj h.symm))
  have s3 : star (𝐏 j) = star (𝐏 j) * 𝐏 j := by
    conv_lhs => rw [← mul_one (star (𝐏 j)), ← hS.sum, Finset.mul_sum]
    rw [Finset.sum_eq_single j (fun l hl hlj => s2 l hl hlj) (fun h => absurd hj h)]
  calc star (𝐏 j) = star (𝐏 j) * 𝐏 j := s3
    _ = star (star (𝐏 j) * 𝐏 j) := by rw [star_mul, star_star]
    _ = star (star (𝐏 j)) := by rw [← s3]
    _ = 𝐏 j := star_star _

/-- `𝖱(δ)` is unitary (only `hP1` and the commutation of the two representations are used). -/
theorem RdI_unitary_gen (hc : ∀ a b c e, Commute (LA.g a b) (LB.g c e))
    (hS : Spec (icS s t) (omC s t) (icOm LA.g LB.g)) (hA : StarG LA) (hB : StarG LB) (δ : ℝ) :
    star (RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ)
        * RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ = 1 ∧
      RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ
        * star (RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ) = 1 := by
  have hst : star (RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ)
      = ∑ j ∈ icS s t, star (rhoI (s + t) δ j) • 𝐏 j := by
    unfold RdI
    rw [star_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [star_smul, star_spP hc hS hA hB hj]
  constructor
  · rw [hst, Finset.sum_mul, ← hS.sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [smul_mul_assoc, spP_mul_RdI hS _ _ hj, smul_smul, star_rho_mul (two_le_of_mem hj),
      one_smul]
  · rw [hst, Finset.mul_sum, ← hS.sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_smul_comm, RdI_mul_spP hS _ _ hj, smul_smul, star_rho_mul (two_le_of_mem hj),
      one_smul]

/-- **lem:interchange**: `𝖱(δ)` is unitary. -/
theorem PieriPair.RdI_unitary (H : PieriPair LA LB U) (hA : StarG LA) (hB : StarG LB) (δ : ℝ) :
    star (RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ)
        * RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ = 1 ∧
      RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ
        * star (RdI (icS s t) (omC s t) (icOm LA.g LB.g) (s + t) δ) = 1 :=
  RdI_unitary_gen H.cAB H.spec hA hB δ

end Unitary

end Kpz.Rows.Finite
