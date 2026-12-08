import Kpz.LaxFamily.SuBasis
import Kpz.LaxFamily.WedgeDefs

/-!
# The Lie algebra `su(d)` and its defining representation

From an orthonormal basis `t^b` of the traceless Hermitian `d × d` matrices for
`(x, y) = 2 Tr(xy)` (`IsSuBasis`), `d ≥ 2`, this file constructs the data of sec:groups-axioms
for `G = SU(d)`:

* `suLieAlg`: the structure constants `f_bce = -2i Tr([t^b, t^c] t^e)`, so that
  `[t^b, t^c] = i Σ_e f_bce t^e` (`suF_comm`), with `C_adj = d` (`suF_casimir`) and the
  simplicity of `su(d)` (`suF_simple`);
* `suRep`: the defining representation on `ℂ^d` (`T b = t^b`), irreducible, with `c = 1/(2d)`;
  it satisfies `IsDefiningRep` (`suRep_isDefiningRep`).

Simplicity is proved by complexification. An `ad`-invariant real subspace `S` of `i su(d) ≅ ℝ^N`
spans the complex subspace `{φ(s₁) + i φ(s₂) : s₁, s₂ ∈ S}` of `sl(d, ℂ)` (`φ(v) = Σ_c v_c t^c`),
which is invariant under all commutators (`IsAdInv`). If it is nonzero, it contains a matrix unit
`E_pq`, `p ≠ q`, hence all of them and all of `sl(d, ℂ)` (`IsAdInv.traceless_mem`); comparing
Hermitian parts gives `S = ℝ^N`.
-/

noncomputable section

set_option linter.unusedSimpArgs false

open Matrix Finset

namespace Kpz.LaxFamily

/-! ### Subspaces of `𝔤𝔩(d, ℂ)` closed under commutators -/

section Ideal

variable {d : ℕ}

/-- A complex subspace of `𝔤𝔩(d, ℂ)` closed under all commutators `Y ↦ AY - YA`. -/
def IsAdInv (J : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℂ, ∀ Y ∈ J, A * Y - Y * A ∈ J

/-- For idempotents `e`, `f` with `ef = fe = 0`:
`[f, [e, Y]] + [e, [f, [e, Y]]] = -2 eYf`. -/
lemma sandwich_identity {R : Type*} [Ring R] (e f Y : R) (hee : e * e = e) (hef : e * f = 0)
    (hfe : f * e = 0) :
    (f * (e * Y - Y * e) - (e * Y - Y * e) * f)
      + (e * (f * (e * Y - Y * e) - (e * Y - Y * e) * f)
        - (f * (e * Y - Y * e) - (e * Y - Y * e) * f) * e)
      = -(e * Y * f + e * Y * f) := by
  have h1 : ∀ X, e * (f * X) = 0 := fun X => by rw [← mul_assoc, hef, zero_mul]
  have h2 : ∀ X, f * (e * X) = 0 := fun X => by rw [← mul_assoc, hfe, zero_mul]
  have h3 : ∀ X, e * (e * X) = e * X := fun X => by rw [← mul_assoc, hee]
  simp only [mul_sub, sub_mul, mul_assoc, mul_neg, neg_mul, hef, hfe, hee, h1, h2, h3, mul_zero,
    sub_zero, zero_sub, neg_neg]
  abel

variable {J : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)}

/-- If `Y ∈ J` and `p ≠ q`, then `Y_pq E_pq ∈ J`. -/
lemma IsAdInv.single_entry_mem (hJ : IsAdInv J) {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ J)
    {p q : Fin d} (hpq : p ≠ q) : single p q (Y p q) ∈ J := by
  set e : Matrix (Fin d) (Fin d) ℂ := single p p 1
  set f : Matrix (Fin d) (Fin d) ℂ := single q q 1
  have hee : e * e = e := by simp [e]
  have hef : e * f = 0 := by simp [e, f, hpq]
  have hfe : f * e = 0 := by simp [e, f, hpq.symm]
  have heYf : e * Y * f = single p q (Y p q) := by simp [e, f]
  have h1 := hJ e Y hY
  have h2 := hJ f _ h1
  have h3 := hJ e _ h2
  have h4 := J.add_mem h2 h3
  rw [sandwich_identity e f Y hee hef hfe, heYf] at h4
  have h5 := J.neg_mem h4
  rw [neg_neg, ← two_smul ℂ] at h5
  have h6 := J.smul_mem (1 / 2 : ℂ) h5
  rwa [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h6

lemma IsAdInv.single_mem_of_entry (hJ : IsAdInv J) {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ J)
    {p q : Fin d} (hpq : p ≠ q) (hne : Y p q ≠ 0) : single p q (1 : ℂ) ∈ J := by
  have h := J.smul_mem (Y p q)⁻¹ (hJ.single_entry_mem hY hpq)
  rwa [smul_single, smul_eq_mul, inv_mul_cancel₀ hne] at h

/-- A nonzero traceless element of `J` puts some `E_pq`, `p ≠ q`, in `J`. -/
lemma IsAdInv.exists_single_mem (hJ : IsAdInv J) {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ J)
    (htr : trace Y = 0) (hY0 : Y ≠ 0) : ∃ p q : Fin d, p ≠ q ∧ single p q (1 : ℂ) ∈ J := by
  by_cases hoff : ∃ p q : Fin d, p ≠ q ∧ Y p q ≠ 0
  · obtain ⟨p, q, hpq, hne⟩ := hoff
    exact ⟨p, q, hpq, hJ.single_mem_of_entry hY hpq hne⟩
  push Not at hoff
  obtain ⟨i0, j0, hij0⟩ : ∃ i j, Y i j ≠ 0 := by
    by_contra h; push Not at h; exact hY0 (Matrix.ext h)
  have hdiag : ∃ p q : Fin d, Y p p ≠ Y q q := by
    by_contra hall; push Not at hall
    have hd : (Fintype.card (Fin d) : ℂ) ≠ 0 := by
      rw [Fintype.card_fin]; exact_mod_cast (show d ≠ 0 from fun h => (h ▸ i0).elim0)
    have hsum : trace Y = (Fintype.card (Fin d) : ℂ) * Y i0 i0 := by
      simp only [trace, diag_apply]
      rw [Finset.sum_congr rfl fun p _ => hall p i0, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [htr] at hsum
    have h0 : Y i0 i0 = 0 := by
      rcases mul_eq_zero.mp hsum.symm with h | h
      · exact absurd h hd
      · exact h
    apply hij0
    by_cases h : i0 = j0
    · subst h; exact h0
    · exact hoff i0 j0 h
  obtain ⟨p, q, hne⟩ := hdiag
  have hpq : p ≠ q := fun h => hne (h ▸ rfl)
  refine ⟨p, q, hpq, ?_⟩
  have h := hJ (single p q 1) Y hY
  have e : single p q (1 : ℂ) * Y - Y * single p q 1 = single p q (Y q q - Y p p) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply]
    by_cases hi : p = i <;> by_cases hj : q = j
    · subst hi hj; simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    · simp [hi, hj, Finset.sum_ite_eq, Finset.sum_ite_eq']
      rw [hoff q j hj]
    · simp [hi, hj, Finset.sum_ite_eq, Finset.sum_ite_eq']
      rw [hoff i p (Ne.symm hi)]
    · simp [hi, hj]
  rw [e] at h
  exact hJ.single_mem_of_entry h hpq (by rw [single_apply_same]; exact sub_ne_zero.mpr hne.symm)

/-- One matrix unit `E_pq`, `p ≠ q`, in `J` puts every `E_rs`, `r ≠ s`, in `J`. -/
lemma IsAdInv.single_mem_all (hJ : IsAdInv J) {p q : Fin d} (hpq : p ≠ q)
    (hE : single p q (1 : ℂ) ∈ J) {r s : Fin d} (hrs : r ≠ s) : single r s (1 : ℂ) ∈ J := by
  set W : Matrix (Fin d) (Fin d) ℂ := single p q 1 * single q s 1 - single q s 1 * single p q 1
  have hW : W ∈ J := by
    have := J.neg_mem (hJ (single q s 1) _ hE)
    rwa [neg_sub] at this
  set M : Matrix (Fin d) (Fin d) ℂ := single r p 1 * W - W * single r p 1
  have hM : M ∈ J := hJ _ _ hW
  refine hJ.single_mem_of_entry hM hrs ?_
  have hWps : W p s = 1 := by
    simp only [W, Matrix.sub_apply, single_mul_apply_same, single_apply_same, one_mul]
    rw [single_mul_apply_of_ne _ _ _ _ _ hpq, sub_zero]
  by_cases hsp : s = p
  · subst hsp
    have hWrr : W r r = if r = q then -1 else 0 := by
      simp only [W, single_mul_single_same, one_mul, Matrix.sub_apply, single_apply]
      by_cases hrq : r = q
      · subst hrq; simp [hrs, hpq, hpq.symm]
      · simp [hrq, hrs, Ne.symm hrq, Ne.symm hrs]
    have : M r s = 1 - W r r := by
      simp only [M, Matrix.sub_apply, single_mul_apply_same, one_mul, hWps,
        mul_single_apply_same, mul_one]
    rw [this, hWrr]
    split_ifs <;> norm_num
  · have : M r s = 1 := by
      simp only [M, Matrix.sub_apply, single_mul_apply_same, one_mul, hWps]
      rw [mul_single_apply_of_ne _ _ _ _ _ hsp, sub_zero]
    rw [this]; exact one_ne_zero

/-- A nonzero traceless element of `J` puts every traceless matrix in `J`: the nonzero subspaces
of `sl(d, ℂ)` closed under commutators are all of `sl(d, ℂ)`. -/
lemma IsAdInv.traceless_mem (hJ : IsAdInv J) {Y : Matrix (Fin d) (Fin d) ℂ} (hY : Y ∈ J)
    (htr : trace Y = 0) (hY0 : Y ≠ 0) (M : Matrix (Fin d) (Fin d) ℂ) (hM : trace M = 0) :
    M ∈ J := by
  obtain ⟨p, q, hpq, hE⟩ := hJ.exists_single_mem hY htr hY0
  have hall : ∀ r s : Fin d, r ≠ s → single r s (1 : ℂ) ∈ J :=
    fun r s hrs => hJ.single_mem_all hpq hE hrs
  have hdg : ∀ i : Fin d, single i i (1 : ℂ) - single p p 1 ∈ J := by
    intro i
    by_cases hi : i = p
    · subst hi; rw [sub_self]; exact J.zero_mem
    · have h := hJ (single i p 1) _ (hall p i (Ne.symm hi))
      rwa [single_mul_single_same, single_mul_single_same, one_mul] at h
  have e : M = ∑ i, ∑ j, (if i = j then M i i • (single i i (1 : ℂ) - single p p 1)
      else single i j (M i j)) := by
    ext a b
    simp only [Matrix.sum_apply]
    have hterm : ∀ i j, (if i = j then M i i • (single i i (1 : ℂ) - single p p 1)
        else single i j (M i j)) a b
        = (if i = a ∧ j = b then M a b else 0)
          - (if i = j ∧ p = a ∧ p = b then M i i else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        by_cases hia : i = a <;> by_cases hib : i = b <;> by_cases hpa : p = a <;>
          by_cases hpb : p = b <;> simp [hia, hib, hpa, hpb, single_apply] <;> grind
      · rw [if_neg hij, single_apply]
        simp only [hij, false_and, if_false, sub_zero]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h; rfl
        · rfl
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hA : ∑ i, ∑ j, (if i = a ∧ j = b then M a b else 0) = M a b := by
      rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)]
      rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have hB : ∀ i, ∑ j, (if i = j ∧ p = a ∧ p = b then M i i else 0)
        = if p = a ∧ p = b then M i i else 0 := by
      intro i
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp
    have hM' : ∑ i, M i i = 0 := hM
    rw [hA]
    simp_rw [hB]
    by_cases hc : p = a ∧ p = b
    · obtain ⟨rfl, rfl⟩ := hc; simp [hM']
    · simp [hc]
  rw [e]
  refine J.sum_mem fun i _ => J.sum_mem fun j _ => ?_
  split_ifs with hij
  · exact J.smul_mem _ (hdg i)
  · have := J.smul_mem (M i j) (hall i j hij)
    rwa [smul_single, smul_eq_mul, mul_one] at this

end Ideal

/-! ### Structure constants -/

section Structure

variable {N d : ℕ}

/-- For Hermitian `A`, `B`, `Tr(AB)` is real. -/
lemma trace_mul_re_of_herm {A B : Matrix (Fin d) (Fin d) ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ((trace (A * B)).re : ℂ) = trace (A * B) := by
  apply Complex.conj_eq_iff_re.mp
  change star (trace (A * B)) = trace (A * B)
  rw [← trace_conjTranspose, conjTranspose_mul, hA, hB, trace_mul_comm]

/-- `Tr([B, C] X) = -Tr(C [B, X])`. -/
lemma trace_comm_mul (B C X : Matrix (Fin d) (Fin d) ℂ) :
    trace ((B * C - C * B) * X) = -trace (C * (B * X - X * B)) := by
  rw [sub_mul, trace_sub, mul_sub, trace_sub, Matrix.mul_assoc B C X, trace_mul_comm B (C * X),
    Matrix.mul_assoc C B X, ← Matrix.mul_assoc C X B]
  ring

/-- The structure constants `f_bce = -2i Tr([t^b, t^c] t^e)`. -/
def suF (T : Fin N → Matrix (Fin d) (Fin d) ℂ) (b c e : Fin N) : ℝ :=
  (-2 * Complex.I * trace ((T b * T c - T c * T b) * T e)).re

variable {T : Fin N → Matrix (Fin d) (Fin d) ℂ}

lemma suF_anti (b c e : Fin N) : suF T c b e = -suF T b c e := by
  unfold suF
  rw [show T c * T b - T b * T c = -(T b * T c - T c * T b) by abel, Matrix.neg_mul, trace_neg,
    mul_neg, Complex.neg_re]

lemma suF_cyc (b c e : Fin N) : suF T c e b = suF T b c e := by
  unfold suF
  congr 2
  rw [sub_mul, sub_mul, trace_sub, trace_sub, trace_mul_cycle (T c) (T e) (T b),
    trace_mul_cycle (T e) (T c) (T b), trace_mul_cycle (T b) (T e) (T c)]

variable (hT : IsSuBasis T)
include hT

lemma comm_herm (b c : Fin N) :
    (-Complex.I • (T b * T c - T c * T b))ᴴ = -Complex.I • (T b * T c - T c * T b) := by
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hT.herm b,
    hT.herm c]
  have : star (-Complex.I) = Complex.I := by simp [Complex.conj_I]
  rw [this, show T c * T b - T b * T c = -(T b * T c - T c * T b) by abel, smul_neg, neg_smul]

lemma suF_eq (b c e : Fin N) :
    (suF T b c e : ℂ) = -2 * Complex.I * trace ((T b * T c - T c * T b) * T e) := by
  have e1 : -2 * Complex.I * trace ((T b * T c - T c * T b) * T e)
      = 2 * trace ((-Complex.I • (T b * T c - T c * T b)) * T e) := by
    rw [smul_mul_assoc, trace_smul, smul_eq_mul]; ring
  have h := trace_mul_re_of_herm (comm_herm hT b c) (hT.herm e)
  rw [suF, e1]
  have e2 : (2 * trace (-Complex.I • (T b * T c - T c * T b) * T e)).re
      = 2 * (trace (-Complex.I • (T b * T c - T c * T b) * T e)).re := by
    simp [Complex.mul_re]
  rw [e2]; push_cast; rw [h]

/-- `[t^b, t^c] = i Σ_e f_bce t^e`. -/
lemma suF_comm (b c : Fin N) :
    T b * T c - T c * T b = Complex.I • ∑ e, (suF T b c e : ℂ) • T e := by
  have htr : trace (-Complex.I • (T b * T c - T c * T b)) = 0 := by
    rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero]
  have h := hT.complete_herm _ (comm_herm hT b c) htr
  have hcoef : ∀ e, 2 * trace (T e * (-Complex.I • (T b * T c - T c * T b)))
      = (suF T b c e : ℂ) := by
    intro e
    rw [suF_eq hT, mul_smul_comm, trace_smul, trace_mul_comm, smul_eq_mul]; ring
  simp_rw [hcoef] at h
  rw [← h, smul_smul]
  simp

/-- `Σ_b Σ_e f_bce f_bge = d δ_cg`: the adjoint Casimir of `su(d)` is `C_adj = d`. -/
theorem suF_casimir (hd : d ≠ 0) (c g : Fin N) :
    ∑ b, ∑ e, suF T b c e * suF T b g e = if c = g then (d : ℝ) else 0 := by
  apply Complex.ofReal_injective
  push_cast
  have key : ∀ b, ∑ e, (suF T b c e : ℂ) * suF T b g e
      = -2 * trace ((T b * T c - T c * T b) * (T b * T g - T g * T b)) := by
    intro b
    have hB : trace (T b * T g - T g * T b) = 0 := by rw [trace_sub, trace_mul_comm, sub_self]
    have hBc := hT.complete _ hB
    have e1 : trace ((T b * T c - T c * T b) * (T b * T g - T g * T b))
        = ∑ e, 2 * trace (T e * (T b * T g - T g * T b))
          * trace ((T b * T c - T c * T b) * T e) := by
      conv_lhs => rw [hBc]
      rw [Finset.mul_sum, trace_sum]
      simp_rw [mul_smul_comm, trace_smul, smul_eq_mul]
    simp_rw [suF_eq hT]
    rw [e1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [trace_mul_comm (T e)]
    ring_nf; rw [Complex.I_sq]; ring
  simp_rw [key]
  have e3 : ∑ b, -2 * trace ((T b * T c - T c * T b) * (T b * T g - T g * T b))
      = 2 * trace (T c * ∑ b, (T b * (T b * T g - T g * T b) - (T b * T g - T g * T b) * T b)) := by
    rw [Matrix.mul_sum, trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [trace_comm_mul]; ring
  rw [e3, hT.cas hd _ (hT.trace_eq_zero g), mul_smul_comm, trace_smul, hT.trace_mul c g,
    smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-! ### Simplicity -/

/-- `φ(v) = Σ_c v_c t^c`. -/
def suEmb (T : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (Fin N → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun v := ∑ c, (v c : ℂ) • T c
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul, Complex.coe_smul]

omit hT in
lemma suEmb_apply (v : Fin N → ℝ) : suEmb T v = ∑ c, (v c : ℂ) • T c := rfl

lemma coef_suEmb (v : Fin N → ℝ) (c : Fin N) : 2 * trace (T c * suEmb T v) = (v c : ℂ) := by
  rw [suEmb_apply, Finset.mul_sum, trace_sum]
  simp_rw [mul_smul_comm, trace_smul, hT.trace_mul c, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

lemma trace_suEmb (v : Fin N → ℝ) : trace (suEmb T v) = 0 := by
  rw [suEmb_apply, trace_sum]
  simp [trace_smul, hT.trace_eq_zero]

/-- `[t^b, φ(v)] = i φ(ad_b v)` with `(ad_b v)_e = Σ_c f_bce v_c`. -/
lemma suEmb_comm (b : Fin N) (v : Fin N → ℝ) :
    T b * suEmb T v - suEmb T v * T b
      = Complex.I • suEmb T (fun e => ∑ c, suF T b c e * v c) := by
  rw [suEmb_apply, suEmb_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have h : ∀ c, T b * ((v c : ℂ) • T c) - ((v c : ℂ) • T c) * T b
      = Complex.I • ∑ e, ((v c : ℂ) * suF T b c e) • T e := by
    intro c
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, suF_comm hT, smul_comm, Finset.smul_sum]
    simp_rw [smul_smul]
  simp_rw [h, ← Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_smul]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit hT in
/-- The complex span `{φ(s₁) + i φ(s₂) : s₁, s₂ ∈ S}` of `φ(S)`. -/
def suCplx (T : Fin N → Matrix (Fin d) (Fin d) ℂ) (S : Submodule ℝ (Fin N → ℝ)) :
    Submodule ℂ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {M | ∃ s₁ ∈ S, ∃ s₂ ∈ S, M = suEmb T s₁ + Complex.I • suEmb T s₂}
  zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    exact ⟨a₁ + b₁, S.add_mem ha₁ hb₁, a₂ + b₂, S.add_mem ha₂ hb₂, by
      simp only [map_add, smul_add]; abel⟩
  smul_mem' := by
    rintro z _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    refine ⟨z.re • a₁ - z.im • a₂, S.sub_mem (S.smul_mem _ ha₁) (S.smul_mem _ ha₂),
      z.im • a₁ + z.re • a₂, S.add_mem (S.smul_mem _ ha₁) (S.smul_mem _ ha₂), ?_⟩
    simp only [map_add, map_sub, map_smul, ← Complex.coe_smul]
    conv_lhs => rw [← Complex.re_add_im z]
    simp only [smul_add, smul_sub, add_smul, smul_smul]
    match_scalars
    · ring
    · ring_nf; simp only [Complex.I_sq]; ring

lemma suCplx_isAdInv (hd : d ≠ 0) (S : Submodule ℝ (Fin N → ℝ))
    (hS : ∀ b, ∀ v ∈ S, (fun e => ∑ c, suF T b c e * v c) ∈ S) : IsAdInv (suCplx T S) := by
  have hb : ∀ b, ∀ Y ∈ suCplx T S, T b * Y - Y * T b ∈ suCplx T S := by
    rintro b _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    refine ⟨-(fun e => ∑ c, suF T b c e * s₂ c), S.neg_mem (hS b s₂ hs₂),
      fun e => ∑ c, suF T b c e * s₁ c, hS b s₁ hs₁, ?_⟩
    have e1 := suEmb_comm hT b s₁
    have e2 := suEmb_comm hT b s₂
    rw [map_neg, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      show T b * suEmb T s₁ + Complex.I • (T b * suEmb T s₂)
        - (suEmb T s₁ * T b + Complex.I • (suEmb T s₂ * T b))
        = (T b * suEmb T s₁ - suEmb T s₁ * T b)
          + Complex.I • (T b * suEmb T s₂ - suEmb T s₂ * T b) by rw [smul_sub]; abel,
      e1, e2, smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  intro A Y hY
  have e : A * Y - Y * A = ∑ b, (2 * trace (T b * A)) • (T b * Y - Y * T b) := by
    conv_lhs => rw [hT.complete_one hd A]
    simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact (suCplx T S).sum_mem fun b _ => (suCplx T S).smul_mem _ (hb b Y hY)

/-- `su(d)` is simple: an `ad`-invariant subspace of `ℝ^N ≅ i su(d)` is `0` or everything. -/
theorem suF_simple (hd : d ≠ 0) (S : Submodule ℝ (Fin N → ℝ))
    (hS : ∀ b, ∀ v ∈ S, (fun e => ∑ c, suF T b c e * v c) ∈ S) : S = ⊥ ∨ S = ⊤ := by
  by_cases h0 : S = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hJ := suCplx_isAdInv hT hd S hS
  have hY : suEmb T v ∈ suCplx T S := ⟨v, hv, 0, S.zero_mem, by simp⟩
  have hY0 : suEmb T v ≠ 0 := by
    intro h; apply hv0; funext c
    have := coef_suEmb hT v c
    rw [h, Matrix.mul_zero, trace_zero, mul_zero] at this
    exact_mod_cast this.symm
  rw [eq_top_iff]
  intro u _
  obtain ⟨s₁, hs₁, s₂, hs₂, he⟩ :=
    hJ.traceless_mem hY (trace_suEmb hT v) hY0 (suEmb T u) (trace_suEmb hT u)
  have : u = s₁ := by
    funext c
    have h1 := coef_suEmb hT u c
    have h2 := coef_suEmb hT s₁ c
    have h3 := coef_suEmb hT s₂ c
    rw [he, mul_add, trace_add, mul_smul_comm, trace_smul, smul_eq_mul] at h1
    have h4 : (u c : ℂ) = s₁ c + Complex.I * s₂ c := by rw [← h1, ← h2, ← h3]; ring
    have := congrArg Complex.re h4
    simpa using this
  rw [this]; exact hs₁

/-! ### The Lie algebra and the defining representation -/

/-- `su(d)` with the structure constants of the orthonormal basis `t^b`, `C_adj = d`. -/
def suLieAlg (hd : 2 ≤ d) : LieAlg N where
  f := suF T
  f_anti := suF_anti
  f_cyc := suF_cyc
  Cadj := d
  Cadj_pos := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                 linarith
  casimir := suF_casimir hT (by omega)
  simple := suF_simple hT (by omega)

/-- The commutant of the `t^b` is `ℂ·1`. -/
lemma irred_of (hd : 2 ≤ d) (M : Matrix (Fin d) (Fin d) ℂ) (hM : ∀ b, M * T b = T b * M) :
    ∃ z : ℂ, M = z • 1 := by
  have hA : ∀ A : Matrix (Fin d) (Fin d) ℂ, M * A = A * M := by
    intro A
    rw [hT.complete_one (by omega) A]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      hM, Matrix.mul_one, Matrix.one_mul]
  set o : Fin d := ⟨0, by omega⟩
  refine ⟨M o o, ?_⟩
  ext i j
  have h := congrFun (congrFun (hA (single j o 1)) i) o
  rw [mul_single_apply_same, mul_one] at h
  rw [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [single_mul_apply_same, one_mul, if_pos rfl, mul_one]
  · rw [single_mul_apply_of_ne _ _ _ _ _ hij, if_neg hij, mul_zero]

/-- The defining representation of `su(d)` on `ℂ^d`: `T b = t^b`, `c = 1/(2d)`. -/
def suRep (hd : 2 ≤ d) : Rep (suLieAlg hT hd) (Fin d) where
  T := T
  herm := hT.herm
  comm := suF_comm hT
  irred := irred_of hT hd
  cT := 1 / (2 * d)
  trace_orth b c := by
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    unfold ntr
    rw [hT.trace_mul, Fintype.card_fin]
    split_ifs
    · push_cast; field_simp
    · simp

lemma suRep_T (hd : 2 ≤ d) : (suRep hT hd).T = T := rfl

theorem suRep_isDefiningRep (hd : 2 ≤ d) : IsDefiningRep (suRep hT hd) :=
  ⟨hT.trace_eq_zero, hT.trace_mul, hT.span⟩

/-- A nonzero real `y` with `Σ_b y_b t^b` diagonal (here `diag(1, -1, 0, …, 0)`). -/
lemma exists_diag (hd : 2 ≤ d) :
    ∃ y : Fin N → ℝ, y ≠ 0 ∧ ∀ x x', x ≠ x' → (∑ b, (y b : ℂ) • T b) x x' = 0 := by
  set i0 : Fin d := ⟨0, by omega⟩
  set i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  set H : Matrix (Fin d) (Fin d) ℂ := single i0 i0 1 - single i1 i1 1
  have hH : Hᴴ = H := by simp [H, conjTranspose_sub, conjTranspose_single]
  have htr : trace H = 0 := by simp [H, trace_sub]
  have hc := hT.complete_herm H hH htr
  refine ⟨fun b => (2 * trace (T b * H)).re, ?_, ?_⟩
  · have e : ∑ b, (((2 * trace (T b * H)).re : ℝ) : ℂ) • T b = H := by
      conv_rhs => rw [hc]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have := trace_mul_re_of_herm (hT.herm b) hH
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      push_cast; rw [this]
    intro hy
    have hy' : ∀ b, (2 * trace (T b * H)).re = 0 := fun b => congrFun hy b
    simp only [hy', Complex.ofReal_zero, zero_smul, Finset.sum_const_zero] at e
    have := congrFun (congrFun e i0) i0
    simp [H, single_apply, h01.symm] at this
  · intro x x' hxx'
    have e : ∑ b, (((2 * trace (T b * H)).re : ℝ) : ℂ) • T b = H := by
      conv_rhs => rw [hc]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have := trace_mul_re_of_herm (hT.herm b) hH
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      push_cast; rw [this]
    rw [e]
    simp [H, single_apply, hxx']
    grind

end Structure

/-- The represented basis of a defining representation is an orthonormal basis of the traceless
Hermitian matrices. -/
lemma IsDefiningRep.isSuBasis {N d : ℕ} {𝔤 : LieAlg N} {D : Rep 𝔤 (Fin d)}
    (hD : IsDefiningRep D) : IsSuBasis D.T :=
  ⟨D.herm, hD.1, hD.2.1, hD.2.2⟩

end Kpz.LaxFamily
