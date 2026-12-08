import Kpz.LaxFamily.WedgeAux

/-!
# Exterior-power sites: (R3)

lem:wedge-interchange: for `s, t ≥ 1` the unitary `𝖱 = Σ_j (-1)^j P_j` on
`Sym^s ⊗ Sym^t` (`P_j` the spectral projections of `Ω = Σ_pq G^A_pq G^B_qp`, Part I's
`𝖱(0)`, `Kpz.LaxFamily.Ric`) satisfies `𝖱 Z_s Z_t 𝖱 = Z_t Z_s` on `Sym^s ⊗ Sym^t ⊗ ∧^a ℂ^d`.

The proof follows the manuscript.
* `interchange_zero`: the algebraic core. If `[X_A, X_B] = [Ω, X_A]`, `[X_B, X_A] = [Ω, X_B]`,
  `Z_A = X_A - α`, `Z_B = X_B - β`, `Z_A² = W_A`, `Z_B² = W_B`, `Ω` has the spectral projections
  `P_j`, and `P_j X_A P_l = 0` unless `|j - l| ≤ 1`, then `𝖱 Z_A Z_B 𝖱 = Z_B Z_A`.
* `[X_A, X_B] = [Ω, X_A]` is `icOm_comm_icOm` (the `e^∧_pq` satisfy the `𝔤𝔩(d)` relations).
* The selection rule `P_j X_A P_l = 0` for `|j - l| ≥ 2`: the manuscript derives it from Pieri's
  rule for vertical strips. Here it is transferred from Part I: Part I's selection rule
  (`Kpz.Rows.Finite.PieriPair.sel`, from Pieri's rule `Kpz.Inputs.pieri`) for the site `ℂ^d` with its matrix
  units gives `P_j (G^A_pq ⊗ 1) P_l = 0` on `Sym^s ⊗ Sym^t` for every `p, q` (`sel_sym`), since
  the matrix units are linearly independent; hence `P_j X_A P_l = Σ_pq P_j G^A_pq P_l ⊗ e^∧_qp = 0`
  for every site.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Matrix Finset Kpz.Lax Polynomial
open scoped Kronecker

namespace Kpz.LaxFamily

open Kpz.CurrentBound Kpz.Inputs Kpz.Rows.Finite

/-! ### The involution `𝖱 = Σ_j (-1)^j P_j` -/

section Sgn

variable {A : Type*} [Ring A] [Algebra ℂ A] {S : Finset ℕ} {ω : ℕ → ℂ} {x : A}

/-- `𝖱 = Σ_j (-1)^j P_j` for the spectral projections `P_j` of `x`. -/
def sgnR (S : Finset ℕ) (ω : ℕ → ℂ) (x : A) : A := ∑ j ∈ S, ((-1 : ℂ) ^ j) • spP S ω x j

lemma sgnR_mul_spP (hx : Spec S ω x) {l : ℕ} (hl : l ∈ S) :
    sgnR S ω x * spP S ω x l = ((-1 : ℂ) ^ l) • spP S ω x l := by
  unfold sgnR
  rw [Finset.sum_mul]
  simp_rw [smul_mul_assoc, hx.mul hl, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' S l, if_pos hl]

lemma spP_mul_sgnR (hx : Spec S ω x) {j : ℕ} (hj : j ∈ S) :
    spP S ω x j * sgnR S ω x = ((-1 : ℂ) ^ j) • spP S ω x j := by
  unfold sgnR
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [mul_smul_comm, hx.mul hj, if_pos rfl]
  · intro k hk hkj; rw [mul_smul_comm, hx.mul hk, if_neg (Ne.symm hkj), smul_zero]
  · intro hj'; exact absurd hj hj'

lemma sgnR_sq (hx : Spec S ω x) : sgnR S ω x * sgnR S ω x = 1 := by
  nth_rw 2 [sgnR]
  rw [Finset.mul_sum, ← hx.sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mul_smul_comm, sgnR_mul_spP hx hj, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_smul]

lemma spP_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (S : Finset ℕ) (ω : ℕ → ℂ)
    (x : A) (j : ℕ) : f (spP S ω x j) = spP S ω (f x) j := by
  unfold spP; rw [aeval_algHom_apply]

lemma sgnR_map {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (S : Finset ℕ) (ω : ℕ → ℂ)
    (x : A) : f (sgnR S ω x) = sgnR S ω (f x) := by
  unfold sgnR; simp only [map_sum, map_smul, spP_map]

lemma Spec.map' {B : Type*} [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) (hx : Spec S ω x) :
    Spec S ω (f x) :=
  ⟨hx.inj, hx.ne, by rw [aeval_algHom_apply, hx.nod, map_zero]⟩

end Sgn

/-! ### The algebraic core -/

section Core

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The argument of lem:wedge-interchange in an abstract algebra. -/
lemma interchange_zero {S : Finset ℕ} {ω : ℕ → ℂ} {Om XA XB ZA ZB : A} {α β WA WB : ℂ}
    (hS : Spec S ω Om)
    (hAB : XA * XB - XB * XA = Om * XA - XA * Om)
    (hBA : XB * XA - XA * XB = Om * XB - XB * Om)
    (hsel : ∀ j ∈ S, ∀ l ∈ S, j ≠ l → j ≠ l + 1 → l ≠ j + 1 →
      spP S ω Om j * XA * spP S ω Om l = 0)
    (hZA : ZA = XA - α • 1) (hZB : ZB = XB - β • 1)
    (hA : ZA * ZA = WA • 1) (hB : ZB * ZB = WB • 1) :
    sgnR S ω Om * (ZA * ZB) * sgnR S ω Om = ZB * ZA := by
  -- `[Z_A, Z_B] = [Ω, Z_A]`
  have hK : ZA * ZB - ZB * ZA = Om * ZA - ZA * Om := by
    have e1 : ZA * ZB - ZB * ZA = XA * XB - XB * XA := by
      rw [hZA, hZB]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      module
    have e2 : Om * ZA - ZA * Om = Om * XA - XA * Om := by
      rw [hZA]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [e1, e2, hAB]
  -- `Z_A + Z_B` commutes with `Ω`
  have hSig : Commute Om (ZA + ZB) := by
    have e1 : ZA + ZB = (XA + XB) - (α + β) • (1 : A) := by rw [hZA, hZB]; module
    have e2 : Om * (XA + XB) = (XA + XB) * Om := by
      have : Om * (XA + XB) - (XA + XB) * Om = (Om * XA - XA * Om) + (Om * XB - XB * Om) := by
        noncomm_ring
      rw [← sub_eq_zero, this, ← hAB, ← hBA]; noncomm_ring
    rw [e1]
    exact Commute.sub_right e2 ((Commute.one_right _).smul_right _)
  -- the anticommutator commutes with `𝖱`
  have hAn : ZA * ZB + ZB * ZA = (ZA + ZB) * (ZA + ZB) - (WA + WB) • (1 : A) := by
    rw [add_smul, ← hA, ← hB]; noncomm_ring
  have hRAn : Commute (sgnR S ω Om) (ZA * ZB + ZB * ZA) := by
    have hP : ∀ j, Commute (spP S ω Om j) (ZA + ZB) := fun j =>
      (commute_spP hSig.symm S ω j).symm
    have h2 : ∀ j, Commute (spP S ω Om j) (ZA * ZB + ZB * ZA) := by
      intro j; rw [hAn]
      exact ((hP j).mul_right (hP j)).sub_right ((Commute.one_right _).smul_right _)
    unfold sgnR
    exact Commute.sum_left _ _ _ fun j _ => (h2 j).smul_left _
  -- `𝖱 [Z_A, Z_B] 𝖱 = -[Z_A, Z_B]`
  have hRKR : sgnR S ω Om * (ZA * ZB - ZB * ZA) * sgnR S ω Om = -(ZA * ZB - ZB * ZA) := by
    have hdec := hS.decomp (ZA * ZB - ZB * ZA)
    have hterm : ∀ j ∈ S, ∀ l ∈ S,
        sgnR S ω Om * (spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) * sgnR S ω Om
          = -(spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) := by
      intro j hj l hl
      have e1 : sgnR S ω Om * (spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) * sgnR S ω Om
          = ((-1 : ℂ) ^ j * (-1) ^ l) • (spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) := by
        calc sgnR S ω Om * (spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) * sgnR S ω Om
            = (sgnR S ω Om * spP S ω Om j) * (ZA * ZB - ZB * ZA)
                * (spP S ω Om l * sgnR S ω Om) := by noncomm_ring
          _ = _ := by
            rw [sgnR_mul_spP hS hj, spP_mul_sgnR hS hl]
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1
            ring
      have e2 : spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l
          = (ω j - ω l) • (spP S ω Om j * ZA * spP S ω Om l) := by
        rw [hK]
        calc spP S ω Om j * (Om * ZA - ZA * Om) * spP S ω Om l
            = (spP S ω Om j * Om) * ZA * spP S ω Om l
                - spP S ω Om j * ZA * (Om * spP S ω Om l) := by noncomm_ring
          _ = (ω j • spP S ω Om j) * ZA * spP S ω Om l
                - spP S ω Om j * ZA * (ω l • spP S ω Om l) := by rw [hS.eig' hj, hS.eig hl]
          _ = _ := by simp only [smul_mul_assoc, mul_smul_comm, sub_smul]
      rw [e1]
      by_cases h0 : j = l
      · subst h0; rw [e2, sub_self, zero_smul, smul_zero, neg_zero]
      by_cases hadj : j = l + 1 ∨ l = j + 1
      · have : (-1 : ℂ) ^ j * (-1) ^ l = -1 := by
          rw [← pow_add]
          rcases hadj with h | h
          · subst h; exact Odd.neg_one_pow ⟨l, by ring⟩
          · subst h; exact Odd.neg_one_pow ⟨j, by ring⟩
        rw [this, neg_one_smul]
      · push_neg at hadj
        have hz : spP S ω Om j * ZA * spP S ω Om l = 0 := by
          rw [hZA, mul_sub, sub_mul, hsel j hj l hl h0 hadj.1 hadj.2, mul_smul_comm, mul_one,
            smul_mul_assoc, hS.mul hl, if_neg h0, smul_zero, sub_zero]
        rw [e2, hz, smul_zero, smul_zero, neg_zero]
    calc sgnR S ω Om * (ZA * ZB - ZB * ZA) * sgnR S ω Om
        = sgnR S ω Om * (∑ j ∈ S, ∑ l ∈ S, spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l)
            * sgnR S ω Om := by rw [← hdec]
      _ = ∑ j ∈ S, ∑ l ∈ S, sgnR S ω Om
            * (spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) * sgnR S ω Om := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ j ∈ S, ∑ l ∈ S, -(spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) :=
          Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun l hl => hterm j hj l hl
      _ = -(∑ j ∈ S, ∑ l ∈ S, spP S ω Om j * (ZA * ZB - ZB * ZA) * spP S ω Om l) := by
          simp only [Finset.sum_neg_distrib]
      _ = _ := by rw [← hdec]
  -- conclusion
  have e : ZA * ZB = (1 / 2 : ℂ) • ((ZA * ZB + ZB * ZA) + (ZA * ZB - ZB * ZA)) := by module
  have l1 : ∀ (c : ℂ) (Y : A), sgnR S ω Om * (c • Y) * sgnR S ω Om
      = c • (sgnR S ω Om * Y * sgnR S ω Om) := by
    intro c Y; rw [mul_smul_comm, smul_mul_assoc]
  have l2 : ∀ Y Y' : A, sgnR S ω Om * (Y + Y') * sgnR S ω Om
      = sgnR S ω Om * Y * sgnR S ω Om + sgnR S ω Om * Y' * sgnR S ω Om := by
    intro Y Y'; noncomm_ring
  rw [e, l1, l2, hRKR, hRAn.eq, mul_assoc, sgnR_sq hS, mul_one]
  module

/-- `[X_A, X_B] = [Ω, X_A]` and `[X_B, X_A] = [Ω, X_B]` for `X_A = Σ G^A_pq e_qp`,
`X_B = Σ G^B_pq e_qp`, `Ω = Σ G^A_pq G^B_qp` (proof of lem:wedge-interchange). -/
lemma wedge_comm_pair {d s t a : ℕ} (gA : GlRel A d s) (gB : GlRel A d t) (e : WRel A d a)
    (cAB : ∀ p q r u, Commute (gA.g p q) (gB.g r u))
    (cAe : ∀ p q r u, Commute (gA.g p q) (e.g r u))
    (cBe : ∀ p q r u, Commute (gB.g p q) (e.g r u)) :
    icOm gA.g e.g * icOm gB.g e.g - icOm gB.g e.g * icOm gA.g e.g
        = icOm gA.g gB.g * icOm gA.g e.g - icOm gA.g e.g * icOm gA.g gB.g ∧
      icOm gB.g e.g * icOm gA.g e.g - icOm gA.g e.g * icOm gB.g e.g
        = icOm gA.g gB.g * icOm gB.g e.g - icOm gB.g e.g * icOm gA.g gB.g := by
  refine ⟨icOm_comm_icOm (GlRel.glComm gA) e.glComm cAB cAe cBe, ?_⟩
  have h := icOm_comm_icOm (GlRel.glComm gB) e.glComm (fun p q r u => (cAB r u p q).symm) cBe cAe
  rwa [icOm_swap cAB] at h

end Core

/-! ### Three-factor embeddings -/

section Emb

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ']

lemma emb12_comm_site (P : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ' κ' ℂ) :
    emb12 P * emb23 (ι := ι) (siteHom κ κ' Y) = emb23 (siteHom κ κ' Y) * emb12 P := by
  rw [← emb13_siteHom, ← rA_siteHom, ← rA_auxHom, ← map_mul, ← map_mul, aux_site_comm]

lemma emb12_mul_site_apply (M : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ' κ' ℂ) (i i' : ι)
    (k k' : κ) (x x' : κ') :
    ((emb12 (κ' := κ') M * emb23 (ι := ι) (siteHom κ κ' Y) : Matrix (ι × κ × κ') (ι × κ × κ') ℂ))
      (i, k, x) (i', k', x') = M (i, k) (i', k') * Y x x' := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i', k', x)]
  · simp [emb12_apply, emb23_apply, siteHom_apply, kronecker_apply]
  · rintro ⟨i'', k'', x''⟩ hne
    simp only [emb12_apply, emb23_apply, siteHom_apply, kronecker_apply, Matrix.one_apply]
    by_cases h1 : x = x''
    · by_cases h2 : i'' = i'
      · by_cases h3 : k'' = k'
        · exact absurd (by rw [h1, h2, h3]) hne
        · simp [h3]
      · simp [h2]
    · simp [h1]

lemma emb12_sandwich (A1 A2 A3 : Matrix (ι × κ) (ι × κ) ℂ) (Y : Matrix κ' κ' ℂ) :
    emb12 A1 * (emb12 A2 * emb23 (ι := ι) (siteHom κ κ' Y)) * emb12 A3
      = emb12 (A1 * A2 * A3) * emb23 (ι := ι) (siteHom κ κ' Y) := by
  calc _ = emb12 A1 * emb12 A2 * (emb23 (ι := ι) (siteHom κ κ' Y) * emb12 A3) := by
        simp only [Matrix.mul_assoc]
    _ = emb12 A1 * emb12 A2 * (emb12 A3 * emb23 (ι := ι) (siteHom κ κ' Y)) := by
        rw [emb12_comm_site]
    _ = _ := by rw [emb12_mul, emb12_mul]; simp only [Matrix.mul_assoc]

lemma blk_apply (M : κ' → κ' → Matrix (ι × κ) (ι × κ) ℂ) (i i' : ι) (k k' : κ) (x x' : κ') :
    ((∑ p, ∑ q, emb12 (κ' := κ') (M q p) * emb23 (ι := ι) (siteHom κ κ' (Matrix.single p q 1)) :
        Matrix (ι × κ × κ') (ι × κ × κ') ℂ)) (i, k, x) (i', k', x') = M x' x (i, k) (i', k') := by
  simp only [Matrix.sum_apply, emb12_mul_site_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro q _ hq; simp [hq, Ne.symm hq]
    · simp
  · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp, Ne.symm hp]
  · simp

end Emb

/-! ### The selection rule on `Sym^s ⊗ Sym^t` -/

section Sel

variable (d s t : ℕ)

/-- The spectral projections `P_j` of `Ω` on `Sym^s ⊗ Sym^t`. -/
abbrev P2 (j : ℕ) : Matrix (SAB d s t) (SAB d s t) ℂ :=
  spP (icS s t) (omC s t) (icOm (LA2 d s t).g (LB2 d s t).g) j

lemma spec2 [NeZero d] :
    Spec (icS s t) (omC s t) (icOm (LA2 d s t).g (LB2 d s t).g) :=
  spec_of (fun _ _ _ _ => aux_site_comm _ _) (by
    have : (LA2 d s t).g + (LB2 d s t).g = gTot d s t := rfl
    rw [this, ← CtotM, (Kpz.Inputs.pieri NeZero.one_le s t).hP1])

/-- The selection rule `P_j (G^A_pq ⊗ 1) P_l = 0` on `Sym^s ⊗ Sym^t` for `|j - l| ≥ 2`, from
Part I's selection rule for the site `ℂ^d` (`Kpz.Rows.Finite.PieriPair.sel`). -/
lemma sel_sym [NeZero d] {j l : ℕ} (hj : j ∈ icS s t) (hl : l ∈ icS s t)
    (h0 : j ≠ l) (h1 : j ≠ l + 1) (h2 : l ≠ j + 1) (p q : Fin d) :
    P2 d s t j * (LA2 d s t).g p q * P2 d s t l = 0 := by
  have hsel := (pieriPairT d s t).sel hj hl h0 h1 h2
  have hΩ : icOm (LAt d s t).g (LBt d s t).g
      = emb12 (κ' := Fin d) (icOm (LA2 d s t).g (LB2 d s t).g) := by
    rw [← emb12Hom_apply, icOm_map]
    congr 1 <;> funext a b
    · rw [LAt_g, emb12Hom_apply]
    · rw [LBt_g, emb12Hom_apply]
  have hPk : ∀ k, spP (icS s t) (omC s t) (icOm (LAt d s t).g (LBt d s t).g) k
      = emb12 (κ' := Fin d) (P2 d s t k) := by
    intro k; rw [hΩ, ← emb12Hom_apply, ← spP_map, emb12Hom_apply]
  rw [hPk, hPk] at hsel
  unfold Zop at hsel
  have h22 : P2 d s t j * P2 d s t l = 0 := by rw [(spec2 d s t).mul hl, if_neg h0]
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← emb12_mul, h22, emb12_zero,
    smul_zero, sub_zero] at hsel
  unfold Xop MU.blk at hsel
  have hX : emb12 (κ' := Fin d) (P2 d s t j)
        * (∑ x, ∑ y, (LAt d s t).g y x * (Ut d s t).E x y) * emb12 (P2 d s t l)
      = ∑ x, ∑ y, emb12 (P2 d s t j * (LA2 d s t).g y x * P2 d s t l)
          * emb23 (ι := SymIdx d s) (siteHom (SymIdx d t) (Fin d) (Matrix.single x y 1)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [LAt_g, Ut_E, emb12_sandwich]
  rw [hX] at hsel
  ext ⟨i, k⟩ ⟨i', k'⟩
  have h := congrFun (congrFun hsel (i, k, q)) (i', k', p)
  rw [blk_apply] at h
  simpa using h

end Sel

/-! ### (R3) -/

section R3

variable {N n d a : ℕ} {S : Setting N n} (D : Rep S.𝔤 (Fin d)) (hd : 2 ≤ d)
  (hD : IsDefiningRep D) (w : Fin n ≃ WIdx d a)

/-- `G^A_pq` on `Sym^s ⊗ Sym^t ⊗ V`. -/
abbrev gAw (d n s t : ℕ) : GlRel (Matrix (SymIdx d s × SymIdx d t × Fin n) (SymIdx d s × SymIdx d t × Fin n) ℂ) d s :=
  (wL d n s).map (emb13Hom (SymIdx d s) (SymIdx d t) (Fin n))

/-- `G^B_pq` on `Sym^s ⊗ Sym^t ⊗ V`. -/
abbrev gBw (d n s t : ℕ) : GlRel (Matrix (SymIdx d s × SymIdx d t × Fin n) (SymIdx d s × SymIdx d t × Fin n) ℂ) d t :=
  (wL d n t).map (emb23Hom (SymIdx d s) (SymIdx d t) (Fin n))

/-- `e^∧_pq` on `Sym^s ⊗ Sym^t ⊗ V`. -/
abbrev eW (s t : ℕ) :
    WRel (Matrix (SymIdx d s × SymIdx d t × Fin n) (SymIdx d s × SymIdx d t × Fin n) ℂ) d a :=
  (wE w t).map (emb23Hom (SymIdx d s) (SymIdx d t) (Fin n))

lemma gAw_g (s t : ℕ) (p q : Fin d) :
    (gAw d n s t).g p q = emb12 (κ' := Fin n) ((LA2 d s t).g p q) := by
  simp only [GlRel.map_g, emb13Hom_apply, emb13_auxHom]

lemma gBw_g (s t : ℕ) (p q : Fin d) :
    (gBw d n s t).g p q = emb12 (κ' := Fin n) ((LB2 d s t).g p q) := by
  simp only [GlRel.map_g, emb23Hom_apply, emb23_auxHom]

lemma eW_g13 (s t : ℕ) (p q : Fin d) :
    (eW w s t).g p q = emb13 (κ := SymIdx d t) ((wE w s).g p q) := by
  simp only [WRel.map_g, emb23Hom_apply, emb13_siteHom]

lemma wedge_cAB (s t : ℕ) (p q r u : Fin d) :
    Commute ((gAw d n s t).g p q) ((gBw d n s t).g r u) := by
  rw [gAw_g, gBw_g]
  show _ * _ = _ * _
  rw [← emb12_mul, ← emb12_mul]
  congr 1
  exact aux_site_comm _ _

lemma wedge_cAe (s t : ℕ) (p q r u : Fin d) :
    Commute ((gAw d n s t).g p q) ((eW w s t).g r u) := by
  rw [eW_g13]
  show emb13 _ * emb13 _ = emb13 _ * emb13 _
  rw [← emb13_mul, ← emb13_mul, (wLE_comm w s p q r u).eq]

lemma wedge_cBe (s t : ℕ) (p q r u : Fin d) :
    Commute ((gBw d n s t).g p q) ((eW w s t).g r u) := by
  show emb23 _ * emb23 _ = emb23 _ * emb23 _
  rw [← emb23_mul, ← emb23_mul, (wLE_comm w t p q r u).eq]

lemma wedge_Om (s t : ℕ) :
    icOm (gAw d n s t).g (gBw d n s t).g
      = emb12Hom (SymIdx d s) (SymIdx d t) (Fin n) (icOm (LA2 d s t).g (LB2 d s t).g) := by
  rw [icOm_map]
  congr 1 <;> funext p q
  · rw [gAw_g, emb12Hom_apply]
  · rw [gBw_g, emb12Hom_apply]

lemma wedge_ZA (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (s t : ℕ) :
    emb13 (κ := SymIdx d t) ((wedgeData D hd hD a).Z s)
      = icOm (gAw d n s t).g (eW w s t).g - (((s : ℂ) - a) / 2) • 1 := by
  have h1 : emb13Hom (SymIdx d s) (SymIdx d t) (Fin n) (wXgl w s)
      = icOm (gAw d n s t).g (eW w s t).g := by
    unfold wXgl
    rw [icOm_map]
    congr 1
    funext p q
    rw [eW_g13, emb13Hom_apply]
  rw [wedgeData_Z D hd hD w hV, ← emb13Hom_apply, map_sub, map_smul, map_one, h1]

lemma wedge_ZB (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) (s t : ℕ) :
    emb23 (ι := SymIdx d s) ((wedgeData D hd hD a).Z t)
      = icOm (gBw d n s t).g (eW w s t).g - (((t : ℂ) - a) / 2) • 1 := by
  have h1 : emb23Hom (SymIdx d s) (SymIdx d t) (Fin n) (wXgl w t)
      = icOm (gBw d n s t).g (eW w s t).g := by
    unfold wXgl
    exact icOm_map _ _ _
  rw [wedgeData_Z D hd hD w hV, ← emb23Hom_apply, map_sub, map_smul, map_one, h1]

/-- (R3) for exterior-power sites (lem:wedge-interchange). -/
theorem wedge_R3 (hV : ∀ b, S.V.T b = wedgeOf w (D.T b)) : (wedgeData D hd hD a).R3 := by
  intro s t hs ht
  haveI : NeZero d := ⟨by omega⟩
  have hS2 := spec2 d s t
  have hRic : Ric d s t = sgnR (icS s t) (omC s t) (icOm (LA2 d s t).g (LB2 d s t).g) := by
    unfold Ric RdI sgnR
    exact Finset.sum_congr rfl fun j hj => by rw [rhoI_zero (two_le_of_mem hj)]
  have hRH : (Ric d s t)ᴴ = Ric d s t := by
    have hRR : Ric d s t * Ric d s t = 1 := by rw [hRic]; exact sgnR_sq hS2
    calc (Ric d s t)ᴴ = (Ric d s t * Ric d s t) * (Ric d s t)ᴴ := by rw [hRR, Matrix.one_mul]
      _ = Ric d s t * (Ric d s t * (Ric d s t)ᴴ) := by rw [Matrix.mul_assoc]
      _ = Ric d s t := by rw [Ric_unitary d s t, Matrix.mul_one]
  refine ⟨Ric d s t, Ric_unitary d s t, ?_⟩
  rw [hRH]
  have hemb : emb12 (κ' := Fin n) (Ric d s t)
      = sgnR (icS s t) (omC s t) (icOm (gAw d n s t).g (gBw d n s t).g) := by
    rw [hRic, wedge_Om, ← emb12Hom_apply, sgnR_map]
  have hS := Spec.map' (emb12Hom (SymIdx d s) (SymIdx d t) (Fin n)) hS2
  rw [← wedge_Om] at hS
  have hZA := wedge_ZA D hd hD w hV s t
  have hZB := wedge_ZB D hd hD w hV s t
  have hA : emb13 (κ := SymIdx d t) ((wedgeData D hd hD a).Z s)
        * emb13 (κ := SymIdx d t) ((wedgeData D hd hD a).Z s)
      = (((wedgeData D hd hD a).W s : ℝ) : ℂ) • 1 := by
    rw [← emb13_mul, (wedge_R1 D hd hD w hV s hs).2, emb13_smul, emb13_one]
  have hB : emb23 (ι := SymIdx d s) ((wedgeData D hd hD a).Z t)
        * emb23 (ι := SymIdx d s) ((wedgeData D hd hD a).Z t)
      = (((wedgeData D hd hD a).W t : ℝ) : ℂ) • 1 := by
    rw [← emb23_mul, (wedge_R1 D hd hD w hV t ht).2, emb23_smul, emb23_one]
  obtain ⟨hAB, hBA⟩ := wedge_comm_pair (gAw d n s t) (gBw d n s t) (eW w s t)
    (wedge_cAB s t) (wedge_cAe w s t) (wedge_cBe w s t)
  rw [hemb]
  refine interchange_zero hS hAB hBA ?_ hZA hZB hA hB
  intro j hj l hl h0 h1 h2
  have hPk : ∀ k, spP (icS s t) (omC s t) (icOm (gAw d n s t).g (gBw d n s t).g) k
      = emb12 (κ' := Fin n) (P2 d s t k) := by
    intro k; rw [wedge_Om, ← spP_map, emb12Hom_apply]
  rw [hPk, hPk]
  unfold icOm
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  have he : (eW w s t).g q p
      = emb23 (ι := SymIdx d s) (siteHom (SymIdx d t) (Fin n) (wedgeE w q p)) := rfl
  rw [gAw_g, he, emb12_sandwich, sel_sym d s t hj hl h0 h1 h2, emb12_zero, Matrix.zero_mul]

end R3

end Kpz.LaxFamily
