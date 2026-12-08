import Kpz.Rows.Products

/-!
# The symmetric set `ℛ'` of lem:reality

**lem:reality**.  With `q` real diagonal, the manuscript's `ℛ ⊂ ℋ_0` is the closed
real subspace of vectors that are Hermitian, purely imaginary in the product of the occupation
(standard) bases, invariant under conjugation by `g^{⊗ℤ}` for diagonal unitaries `g`, and of
adjoint type.  Here `Rset` (`ℛ'`) is the closed real subspace of vectors that are
* Hermitian (`Y^* = Y`),
* purely imaginary in the standard basis (`Ȳ = -Y`),
* invariant under conjugation by `Z^{⊗ℤ}`, `Z = diag(1, ω, …, ω^{d-1})` (one diagonal unitary),

with no adjoint-type condition, so `ℛ ⊆ ℛ'`.  The conclusions of lem:reality are proved for
`ℛ'`:
* `xv_mem_Rset`: `𝗑 ∈ ℛ'` for `q` real diagonal;
* `Trow_mem_Rset`, `TrowA_mem_Rset`, `EL_mem_Rset`: the zero-rapidity rows `T_t`, their
  adjoints `T_t^*` and every `E_Λ` map `ℛ'` into itself;
* `noOneSite_of_Rset`: every `Y ∈ ℛ'` has no one-site part at any site (and `Rset_le_H0`:
  `ℛ' ⊆ ℋ_0`).

Downstream (cor:mixed, rem:uniform-null) only "no one-site part" is used, so the adjoint-type
condition is not needed.

The three conditions are stated on word coefficients in the Weyl basis (`RelAt`), where they
read `Y_w = -\overline{Y_{\bar w}}`, `Y_w = ω^{h(w)} \overline{Y_{w^†}}`, `Y_w = ω^{z(w)} Y_w`
(`fL_cj`, `fL_conjTranspose`, `Zc_fL`); on a local algebra they are the matrix conditions
`MatR` (`matR_toMat`, `relAt_of_matR`).  The auxiliary basis of `Sym^s ℂ^d` (`symBasis`) is an
arbitrary orthonormal basis, so "the gate is `i` times a real matrix" is used in the form
`kap R = -R` (`kap_Rg`), with `kap M = V \bar M V^*`, `V = J^*\bar J` (`Vs`) the unitary of
`Sym^s ℂ^d` that conjugates the auxiliary generators (`symG_cj`).  The partial trace over the
auxiliary space is invariant under `V`, so `𝒯_I(\bar Y) = \overline{𝒯_I Y}` (`TcU_cj`).

`localize_products_R` adds `O ∈ ℛ'` to prop:localize-products (`Kpz/Rows/Products.lean`).
-/

set_option linter.unusedSectionVars false

noncomputable section

open Matrix Finset Complex Kpz.Lax Filter Topology
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Setting

variable {d : ℕ} [NeZero d]

/-! ### Roots of unity -/

lemma om_pow_mod (m : ℕ) : om d ^ m = om d ^ (m % d) := by
  conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, om_pow_d, one_pow, one_mul]

lemma om_pow_congr {m n : ℕ} (h : m ≡ n [MOD d]) : om d ^ m = om d ^ n := by
  rw [om_pow_mod m, om_pow_mod n]; exact congrArg _ h

lemma om_pow_ne_zero (m : ℕ) : om d ^ m ≠ 0 := by
  refine pow_ne_zero _ fun h0 => ?_
  have := norm_om (d := d); rw [h0, norm_zero] at this; norm_num at this

lemma star_om_pow_mul (m : ℕ) : star (om d ^ m) * om d ^ m = 1 := by
  rw [star_pow, ← mul_pow, star_om_mul, one_pow]

lemma star_om_pow {m n : ℕ} (h : m + n ≡ 0 [MOD d]) : star (om d ^ m) = om d ^ n := by
  have h2 : om d ^ n * om d ^ m = 1 := by rw [← pow_add, add_comm, om_pow_congr h, pow_zero]
  exact mul_right_cancel₀ (om_pow_ne_zero m) ((star_om_pow_mul m).trans h2.symm)

lemma val_add_modEq (a b : Fin d) : (a + b : Fin d).val ≡ a.val + b.val [MOD d] := by
  rw [Fin.val_add]; exact Nat.mod_modEq _ _

lemma val_neg_add_modEq (a : Fin d) : (-a : Fin d).val + a.val ≡ 0 [MOD d] := by
  have := val_add_modEq (-a) a
  rw [neg_add_cancel] at this
  simpa using this.symm

/-! ### Entrywise conjugation -/

/-- Entrywise complex conjugation of a matrix. -/
def cj {m n : Type*} (M : Matrix m n ℂ) : Matrix m n ℂ := M.map (starRingEnd ℂ)

lemma cj_apply {m n : Type*} (M : Matrix m n ℂ) (i : m) (j : n) : cj M i j = star (M i j) := rfl

lemma cj_mul {m n o : Type*} [Fintype n] (M : Matrix m n ℂ) (N : Matrix n o ℂ) :
    cj (M * N) = cj M * cj N := Matrix.map_mul

lemma cj_conjTranspose {m n : Type*} (M : Matrix m n ℂ) : cj Mᴴ = (cj M)ᴴ := by
  ext i j; simp [cj_apply, conjTranspose_apply]

lemma cj_cj {m n : Type*} (M : Matrix m n ℂ) : cj (cj M) = M := by
  ext i j; simp [cj_apply]

lemma cj_add {m n : Type*} (M N : Matrix m n ℂ) : cj (M + N) = cj M + cj N := by
  ext i j; simp [cj_apply]

lemma cj_sub {m n : Type*} (M N : Matrix m n ℂ) : cj (M - N) = cj M - cj N := by
  ext i j; simp [cj_apply]

lemma cj_neg {m n : Type*} (M : Matrix m n ℂ) : cj (-M) = -cj M := by
  ext i j; simp [cj_apply]

lemma cj_smul {m n : Type*} (c : ℂ) (M : Matrix m n ℂ) : cj (c • M) = star c • cj M := by
  ext i j; simp [cj_apply]

lemma cj_one {n : Type*} [DecidableEq n] : cj (1 : Matrix n n ℂ) = 1 := by
  ext i j; simp [cj_apply, Matrix.one_apply]

lemma cj_sum {m n ι : Type*} (t : Finset ι) (f : ι → Matrix m n ℂ) :
    cj (∑ i ∈ t, f i) = ∑ i ∈ t, cj (f i) := by
  ext i j; simp [cj_apply, Matrix.sum_apply]

lemma cj_kron {α β : Type*} (M : Matrix α α ℂ) (N : Matrix β β ℂ) : cj (M ⊗ₖ N) = cj M ⊗ₖ cj N := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [cj_apply]

lemma trace_cj {n : Type*} [Fintype n] (M : Matrix n n ℂ) : trace (cj M) = star (trace M) := by
  simp [trace, cj_apply, star_sum]

lemma cj_eu (a b : Fin d) : cj (eu a b) = eu a b := by
  unfold eu; ext i j
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h; simp [cj_apply]
  · simp [cj_apply, Matrix.single, h]

lemma cj_loc {r : ℕ} (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) : cj (loc j o) = loc j (cj o) := by
  ext w w'; simp only [cj_apply, loc]; split_ifs <;> simp

/-! ### Letter maps and the Weyl identities -/

/-- `\overline{X^pZ^q} = X^pZ^{-q}`. -/
def lbar (a : Lt d) : Lt d := (a.1, -a.2)

/-- `(X^pZ^q)^* = ω^{pq} X^{-p}Z^{-q}`. -/
def ladj (a : Lt d) : Lt d := (-a.1, -a.2)

/-- The exponent `pq` of the adjoint phase. -/
def hcL (a : Lt d) : ℕ := (a.1 : ℕ) * (a.2 : ℕ)

/-- The clock charge `p` of `X^pZ^q`. -/
def zcL (a : Lt d) : ℕ := (a.1 : ℕ)

lemma lbar_zero : lbar (0 : Lt d) = 0 := by ext <;> simp [lbar]

lemma ladj_zero : ladj (0 : Lt d) = 0 := by ext <;> simp [ladj]

lemma hcL_zero : hcL (0 : Lt d) = 0 := by simp [hcL]

lemma zcL_zero : zcL (0 : Lt d) = 0 := by simp [zcL]

lemma lbar_injective : Function.Injective (lbar (d := d)) := by
  intro a b h; simp only [lbar, Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2

lemma ladj_injective : Function.Injective (ladj (d := d)) := by
  intro a b h; simp only [ladj, Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2

lemma fL_cj (a : Lt d) : cj (fL a) = fL (lbar a) := by
  ext i j
  simp only [cj_apply, fL_apply, lbar]
  split_ifs
  · refine star_om_pow ?_
    have := (val_neg_add_modEq a.2).mul_right (j : ℕ)
    have e : (a.2 : ℕ) * j + (-a.2 : Fin d) * j = ((-a.2 : Fin d) + (a.2 : ℕ)) * j := by ring
    rw [e]; simpa using this
  · simp

lemma fL_conjTranspose (a : Lt d) : (fL a)ᴴ = om d ^ hcL a • fL (ladj a) := by
  ext i j
  simp only [conjTranspose_apply, fL_apply, Matrix.smul_apply, ladj, hcL, smul_eq_mul]
  by_cases h : j = i + a.1
  · rw [if_pos h, if_pos (by rw [h]; simp), ← pow_add]
    refine star_om_pow ?_
    have hj : (j : ℕ) ≡ i + a.1 [MOD d] := by rw [h]; exact val_add_modEq i a.1
    have hq := val_neg_add_modEq a.2
    calc (a.2 : ℕ) * i + ((a.1 : ℕ) * a.2 + (-a.2 : Fin d) * j)
        ≡ (a.2 : ℕ) * i + ((a.1 : ℕ) * a.2 + (-a.2 : Fin d) * (i + a.1)) [MOD d] :=
          Nat.ModEq.add_left _ (Nat.ModEq.add_left _ (hj.mul_left _))
      _ = ((-a.2 : Fin d) + (a.2 : ℕ)) * (i + a.1) := by ring
      _ ≡ 0 * (i + a.1) [MOD d] := hq.mul_right _
      _ = 0 := zero_mul _
  · rw [if_neg h, if_neg (by intro h'; apply h; rw [h']; simp), star_zero, mul_zero]

/-- The clock matrix `Z = diag(1, ω, …, ω^{d-1})`. -/
def Zc : Matrix (Fin d) (Fin d) ℂ := diagonal fun k => om d ^ (k : ℕ)

lemma Zc_unitary : Zc (d := d) * (Zc)ᴴ = 1 := by
  rw [Zc, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  refine congrArg diagonal (funext fun k => ?_)
  simp only [Pi.star_apply]
  rw [mul_comm, star_om_pow_mul]

lemma Zc_fL (a : Lt d) : Zcᴴ * fL a * Zc = star (om d ^ zcL a) • fL a := by
  ext i j
  rw [Zc, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  simp only [Pi.star_apply, fL_apply, zcL]
  split_ifs with h
  · have hi : om d ^ (i : ℕ) = om d ^ (j : ℕ) * om d ^ (a.1 : ℕ) := by
      rw [← pow_add, h]; exact om_pow_congr (val_add_modEq j a.1)
    rw [hi, star_mul']
    have := star_om_pow_mul (d := d) j
    linear_combination (star (om d ^ (a.1 : ℕ)) * om d ^ ((a.2 : ℕ) * j)) * this
  · simp

/-! ### Products over sites -/

lemma tpv_smul {m : ℕ} (c : Fin m → ℂ) (gs : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    tpv (fun j => c j • gs j) = (∏ j, c j) • tpv gs := by
  ext w w'; simp [tpv, Finset.prod_mul_distrib]

lemma cj_tpv {m : ℕ} (gs : Fin m → Matrix (Fin d) (Fin d) ℂ) : cj (tpv gs) = tpv fun j => cj (gs j) := by
  ext w w'; simp [tpv, cj_apply]

variable {r : ℕ}

lemma Fv_cj (v : Fin r → Lt d) : cj (Fv v) = Fv (lbar ∘ v) := by
  unfold Fv; rw [cj_tpv]; simp only [fL_cj, Function.comp]

lemma Fv_conjTranspose (v : Fin r → Lt d) :
    (Fv v)ᴴ = om d ^ (∑ j, hcL (v j)) • Fv (ladj ∘ v) := by
  unfold Fv; rw [tpv_conjTranspose]; simp only [fL_conjTranspose, tpv_smul, Function.comp]
  rw [Finset.prod_pow_eq_pow_sum]

lemma Fv_Zc (v : Fin r → Lt d) :
    tp Zcᴴ * Fv v * tp Zc = star (om d ^ (∑ j, zcL (v j))) • Fv v := by
  unfold Fv tp; rw [tpv_mul, tpv_mul]
  simp only [Zc_fL, tpv_smul]
  rw [← star_prod, Finset.prod_pow_eq_pow_sum]

/-! ### The three relations on the coefficients of a local operator -/

lemma cf_cj (v : Fin r → Lt d) (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v (cj M) = star (cf (lbar ∘ v) M) := by
  unfold cf
  rw [← Fv_cj, ← cj_conjTranspose, star_mul', ← trace_cj, cj_mul, cj_cj]
  simp

lemma cf_conjTranspose (v : Fin r → Lt d) (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v Mᴴ = om d ^ (∑ j, hcL (v j)) * star (cf (ladj ∘ v) M) := by
  unfold cf
  have hF : Fv v = star (om d ^ (∑ j, hcL (v j))) • (Fv (ladj ∘ v))ᴴ := by
    rw [← conjTranspose_smul, ← Fv_conjTranspose, conjTranspose_conjTranspose]
  rw [← conjTranspose_mul, trace_conjTranspose, trace_mul_comm, hF, smul_mul_assoc, trace_smul,
    smul_eq_mul, star_mul', star_star, star_mul']
  simp only [star_inv₀, star_pow, star_natCast]; ring

lemma cf_Zc (v : Fin r → Lt d) (M : Matrix (Cfg d r) (Cfg d r) ℂ) :
    cf v (tp Zc * M * tp Zcᴴ) = om d ^ (∑ j, zcL (v j)) * cf v M := by
  unfold cf
  have e : trace ((Fv v)ᴴ * (tp Zc * M * tp Zcᴴ)) = trace ((tp Zcᴴ * Fv v * tp Zc)ᴴ * M) := by
    rw [conjTranspose_mul, conjTranspose_mul, tp_conjTranspose, tp_conjTranspose,
      conjTranspose_conjTranspose]
    rw [show tp Zcᴴ * ((Fv v)ᴴ * tp Zc) * M = tp Zcᴴ * ((Fv v)ᴴ * tp Zc * M) by
      simp only [Matrix.mul_assoc], trace_mul_comm (tp Zcᴴ)]
    simp only [Matrix.mul_assoc]
  rw [e, Fv_Zc, conjTranspose_smul, star_star, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring

/-- The matrix form of `ℛ'` on a local algebra: purely imaginary, Hermitian, `Z^{⊗r}`-invariant. -/
def MatR (M : Matrix (Cfg d r) (Cfg d r) ℂ) : Prop :=
  cj M = -M ∧ Mᴴ = M ∧ tp Zc * M * tp Zcᴴ = M

/-- The three coefficient relations. -/
def CfRel (M : Matrix (Cfg d r) (Cfg d r) ℂ) (v : Fin r → Lt d) : Prop :=
  cf v M = -star (cf (lbar ∘ v) M) ∧ cf v M = om d ^ (∑ j, hcL (v j)) * star (cf (ladj ∘ v) M) ∧
    cf v M = om d ^ (∑ j, zcL (v j)) * cf v M

lemma cf_neg (v : Fin r → Lt d) (M : Matrix (Cfg d r) (Cfg d r) ℂ) : cf v (-M) = -cf v M := by
  unfold cf; rw [Matrix.mul_neg, trace_neg, mul_neg]

lemma cfRel_of_matR {M : Matrix (Cfg d r) (Cfg d r) ℂ} (hM : MatR M) (v : Fin r → Lt d) :
    CfRel M v := by
  refine ⟨?_, ?_, ?_⟩
  · have h := cf_cj v M; rw [hM.1, cf_neg] at h; rw [← h, neg_neg]
  · have h := cf_conjTranspose v M; rwa [hM.2.1] at h
  · have h := cf_Zc v M; rwa [hM.2.2] at h

lemma matR_of_cfRel {M : Matrix (Cfg d r) (Cfg d r) ℂ} (h : ∀ v, CfRel M v) : MatR M := by
  refine ⟨ext_cf fun v => ?_, ext_cf fun v => ?_, ext_cf fun v => ?_⟩
  · rw [cf_cj, cf_neg, (h v).1, neg_neg]
  · rw [cf_conjTranspose, ← (h v).2.1]
  · rw [cf_Zc, ← (h v).2.2]

lemma MatR.smul_real {M : Matrix (Cfg d r) (Cfg d r) ℂ} (hM : MatR M) (c : ℝ) :
    MatR ((c : ℂ) • M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cj_smul, hM.1, Complex.star_def, Complex.conj_ofReal, smul_neg]
  · rw [conjTranspose_smul, hM.2.1, Complex.star_def, Complex.conj_ofReal]
  · rw [Matrix.mul_smul, Matrix.smul_mul, hM.2.2]

/-! ### `ℛ'` on `ℋ` -/

/-- `w̄`: the letterwise conjugate word. -/
def wbar (w : Word d) : Word d := Finsupp.mapRange lbar lbar_zero w

/-- `w^†`: the letterwise adjoint word. -/
def wadj (w : Word d) : Word d := Finsupp.mapRange ladj ladj_zero w

/-- The exponent of the adjoint phase of a word. -/
def hc (w : Word d) : ℕ := w.sum fun _ a => hcL a

/-- The clock charge of a word. -/
def zc (w : Word d) : ℕ := w.sum fun _ a => zcL a

/-- The three relations of `ℛ'` at the word `w`: `Ȳ = -Y`, `Y^* = Y`, `Z`-invariance. -/
def RelAt (Y : Hs d) (w : Word d) : Prop :=
  (Y : Word d → ℂ) w = -star ((Y : Word d → ℂ) (wbar w)) ∧
    (Y : Word d → ℂ) w = om d ^ hc w * star ((Y : Word d → ℂ) (wadj w)) ∧
    (Y : Word d → ℂ) w = om d ^ zc w * (Y : Word d → ℂ) w

/-- `ℛ'`: Hermitian, purely imaginary, `Z^{⊗ℤ}`-invariant vectors of `ℋ` (lem:reality). -/
def Rset : Set (Hs d) := {Y | ∀ w, RelAt Y w}

lemma wd_comp (f : Lt d → Lt d) (hf : f 0 = 0) (a : ℤ) (v : Fin r → Lt d) :
    wd a (f ∘ v) = Finsupp.mapRange f hf (wd a v) := by
  refine Finsupp.ext fun x => ?_
  simp only [Finsupp.mapRange_apply, wd_apply, wfun, Function.comp]; split_ifs <;> simp [hf]

lemma sum_wd (f : Lt d → ℕ) (hf : f 0 = 0) (a : ℤ) (v : Fin r → Lt d) :
    (wd a v).sum (fun _ l => f l) = ∑ j, f (v j) := by
  rw [Finsupp.sum_of_support_subset (wd a v) (s := (Finset.univ : Finset (Fin r)).image
    fun j : Fin r => a + (j : ℤ)) (Finsupp.support_onFinset_subset) _ (fun _ _ => hf)]
  rw [Finset.sum_image (fun i _ j _ h => Fin.ext (by simpa using h))]
  exact Finset.sum_congr rfl fun j _ => by rw [wd_apply_add]

lemma suppIn_mapRange {f : Lt d → Lt d} (hf : f 0 = 0) (hinj : Function.Injective f) {Λ : Set ℤ}
    {w : Word d} : SuppIn Λ (Finsupp.mapRange f hf w) ↔ SuppIn Λ w := by
  unfold SuppIn; rw [Finsupp.support_mapRange_of_injective hf w hinj]

lemma suppIn_wbar {Λ : Set ℤ} {w : Word d} : SuppIn Λ (wbar w) ↔ SuppIn Λ w :=
  suppIn_mapRange _ lbar_injective

lemma suppIn_wadj {Λ : Set ℤ} {w : Word d} : SuppIn Λ (wadj w) ↔ SuppIn Λ w :=
  suppIn_mapRange _ ladj_injective

lemma relAt_wd_iff (Y : Hs d) (a : ℤ) (v : Fin r → Lt d) :
    RelAt Y (wd a v) ↔ CfRel (toMat a r Y) v := by
  unfold RelAt CfRel hc zc
  rw [cf_toMat, cf_toMat, cf_toMat, wd_comp _ lbar_zero, wd_comp _ ladj_zero, sum_wd _ hcL_zero,
    sum_wd _ zcL_zero]
  rfl

/-- On a local algebra, `MatR` gives the relations at every word supported there. -/
lemma relAt_of_matR {Y : Hs d} {a : ℤ} (hM : MatR (toMat a r Y)) {w : Word d}
    (hw : SuppIn (Iv a r) w) : RelAt Y w := by
  rw [← wd_rst hw, relAt_wd_iff]; exact cfRel_of_matR hM _

lemma matR_toMat {Y : Hs d} (hY : Y ∈ Rset) (a : ℤ) (r : ℕ) : MatR (toMat a r Y) :=
  matR_of_cfRel fun v => (relAt_wd_iff Y a v).1 (hY _)

lemma emb_mem_Rset {a : ℤ} {M : Matrix (Cfg d r) (Cfg d r) ℂ} (hM : MatR M) : emb a r M ∈ Rset := by
  intro w
  by_cases hw : SuppIn (Iv a r) w
  · exact relAt_of_matR (by rwa [toMat_emb]) hw
  · have h0 := emb_apply_out a M hw
    have h1 := emb_apply_out a M (mt suppIn_wbar.1 hw)
    have h2 := emb_apply_out a M (mt suppIn_wadj.1 hw)
    refine ⟨?_, ?_, ?_⟩ <;> simp [h0, h1, h2]

lemma EL_mem_Rset {Y : Hs d} (hY : Y ∈ Rset) (Λ : Set ℤ) : EL Λ Y ∈ Rset := by
  intro w
  classical
  by_cases hw : SuppIn Λ w
  · have e0 : (EL Λ Y : Word d → ℂ) w = Y w := by rw [EL, cproj_apply_pos _ hw]
    have e1 : (EL Λ Y : Word d → ℂ) (wbar w) = Y (wbar w) := by
      rw [EL, cproj_apply_pos _ (suppIn_wbar.2 hw)]
    have e2 : (EL Λ Y : Word d → ℂ) (wadj w) = Y (wadj w) := by
      rw [EL, cproj_apply_pos _ (suppIn_wadj.2 hw)]
    unfold RelAt; rw [e0, e1, e2]; exact hY w
  · have e0 : (EL Λ Y : Word d → ℂ) w = 0 := by rw [EL, cproj_apply_neg _ hw]
    have e1 : (EL Λ Y : Word d → ℂ) (wbar w) = 0 := by
      rw [EL, cproj_apply_neg _ (mt suppIn_wbar.1 hw)]
    have e2 : (EL Λ Y : Word d → ℂ) (wadj w) = 0 := by
      rw [EL, cproj_apply_neg _ (mt suppIn_wadj.1 hw)]
    unfold RelAt; rw [e0, e1, e2]; simp

lemma continuous_coef (w : Word d) : Continuous fun Y : Hs d => (Y : Word d → ℂ) w := by
  have e : (fun Y : Hs d => (Y : Word d → ℂ) w) = fun Y => ⟪ew w, Y⟫_ℂ :=
    funext fun Y => (inner_ew_left w Y).symm
  rw [e]; exact continuous_const.inner continuous_id

/-- `ℛ'` is closed. -/
lemma isClosed_Rset : IsClosed (Rset (d := d)) := by
  have e : Rset (d := d) = ⋂ w, {Y | RelAt Y w} := by ext Y; simp [Rset]
  rw [e]
  refine isClosed_iInter fun w => ?_
  refine (isClosed_eq (continuous_coef w) ((continuous_coef _).star.neg)).inter
    ((isClosed_eq (continuous_coef w) (continuous_const.mul (continuous_coef _).star)).inter
      (isClosed_eq (continuous_coef w) (continuous_const.mul (continuous_coef w))))

lemma zero_mem_Rset : (0 : Hs d) ∈ Rset := fun w => by simp [RelAt]

lemma add_mem_Rset {Y Y' : Hs d} (hY : Y ∈ Rset) (hY' : Y' ∈ Rset) : Y + Y' ∈ Rset := by
  intro w
  obtain ⟨a1, a2, a3⟩ := hY w
  obtain ⟨b1, b2, b3⟩ := hY' w
  simp only [RelAt, lp.coeFn_add, Pi.add_apply, star_add]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a1 + b1
  · linear_combination a2 + b2
  · linear_combination a3 + b3

lemma smul_mem_Rset {Y : Hs d} (hY : Y ∈ Rset) (c : ℝ) : (c : ℂ) • Y ∈ Rset := by
  intro w
  obtain ⟨a1, a2, a3⟩ := hY w
  have hc : star (c : ℂ) = c := by rw [Complex.star_def, Complex.conj_ofReal]
  simp only [RelAt, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul', hc]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (c : ℂ) * a1
  · linear_combination (c : ℂ) * a2
  · linear_combination (c : ℂ) * a3

lemma sum_mem_Rset {ι : Type*} (t : Finset ι) {f : ι → Hs d} (h : ∀ i ∈ t, f i ∈ Rset) :
    ∑ i ∈ t, f i ∈ Rset := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_Rset
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact add_mem_Rset (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `ℛ' ⊆ ℋ_0`. -/
lemma Rset_le_H0 {Y : Hs d} (hY : Y ∈ Rset) : Y ∈ H0 := by
  rw [mem_H0]
  obtain ⟨h1, h2, -⟩ := hY 0
  have e1 : wbar (0 : Word d) = 0 := Finsupp.mapRange_zero
  have e2 : wadj (0 : Word d) = 0 := Finsupp.mapRange_zero
  have e3 : hc (0 : Word d) = 0 := Finsupp.sum_zero_index
  rw [e1] at h1; rw [e2, e3, pow_zero, one_mul] at h2
  linear_combination (h1 + h2) / 2

/-- lem:reality, last claim: every `Y ∈ ℛ'` has no one-site part at any site. -/
theorem noOneSite_of_Rset {Y : Hs d} (hY : Y ∈ Rset) (x : ℤ) : NoOneSite x Y := by
  intro a ha
  obtain ⟨h1, h2, h3⟩ := hY (Finsupp.single x a)
  have ez : zc (Finsupp.single x a) = (a.1 : ℕ) := Finsupp.sum_single_index zcL_zero
  rw [ez] at h3
  by_cases hp : a.1 = 0
  · have eb : wbar (Finsupp.single x a) = Finsupp.single x (lbar a) := Finsupp.mapRange_single
    have ea : wadj (Finsupp.single x a) = Finsupp.single x (lbar a) := by
      rw [wadj, Finsupp.mapRange_single]; congr 1; simp [ladj, lbar, hp]
    have eh : hc (Finsupp.single x a) = 0 := by
      rw [hc, Finsupp.sum_single_index hcL_zero]; simp [hcL, hp]
    rw [eb] at h1; rw [ea, eh, pow_zero, one_mul] at h2
    linear_combination (h1 + h2) / 2
  · have hne : om d ^ (a.1 : ℕ) ≠ 1 := by
      rw [Ne, (om_prim (d := d)).pow_eq_one_iff_dvd]
      intro hdv
      exact hp (Fin.ext (Nat.eq_zero_of_dvd_of_lt hdv a.1.isLt))
    have : (1 - om d ^ (a.1 : ℕ)) * (Y : Word d → ℂ) (Finsupp.single x a) = 0 := by
      linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

/-! ### `𝗑 ∈ ℛ'` -/

lemma cj_Psw {y y' : Fin r} : cj (Psw (d := d) y y') = Psw y y' := by
  unfold Psw Lax.swap
  simp only [cj_sum, cj_mul, siteMU_E, cj_loc, cj_eu]

lemma conjTranspose_of_diag_real {q : Matrix (Fin d) (Fin d) ℂ} (hqd : q.IsDiag) (hqr : cj q = q) :
    qᴴ = q := by
  ext i j
  by_cases h : i = j
  · subst h; rw [conjTranspose_apply, ← cj_apply, hqr]
  · rw [conjTranspose_apply, hqd (Ne.symm h), hqd h, star_zero]

lemma matR_xcur {q : Matrix (Fin d) (Fin d) ℂ} (hqd : q.IsDiag) (hqr : cj q = q) :
    MatR (xcur q (0 : Fin 2) 1) := by
  have hqH : qᴴ = q := conjTranspose_of_diag_real hqd hqr
  unfold xcur
  rw [← Complex.ofReal_inv]
  refine MatR.smul_real (M := jcur q (0 : Fin 2) 1) ⟨?_, ?_, ?_⟩ _
  · unfold jcur
    rw [cj_smul, cj_mul, cj_sub, cj_loc, cj_loc, hqr, cj_Psw]
    simp
  · exact jcur_conjTranspose hqH (by decide)
  · have hZq : Zc * q * Zcᴴ = q := by
      conv_lhs => rw [← hqd.diagonal_diag]
      conv_rhs => rw [← hqd.diagonal_diag]
      rw [Zc, diagonal_mul_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal,
        diagonal_eq_diagonal_iff]
      intro k
      simp only [Pi.star_apply]
      rw [mul_comm (om d ^ (k : ℕ)), mul_assoc, mul_comm (om d ^ (k : ℕ)) (star _), star_om_pow_mul,
        mul_one]
    rw [conj_tp_jcur Zc_unitary, hZq]

/-- lem:reality: `𝗑 ∈ ℛ'` for `q` real diagonal. -/
theorem xv_mem_Rset {q : Matrix (Fin d) (Fin d) ℂ} (hqd : q.IsDiag) (hqr : cj q = q) :
    xv q ∈ Rset := emb_mem_Rset (matR_xcur hqd hqr)

/-! ### The auxiliary conjugation -/

section Aux

variable {s : ℕ}

variable (d s) in
/-- `V = J^* \bar J`: the unitary of `Sym^s ℂ^d` with `\bar G_{ab} = V^* G_{ab} V` (`symG_cj`). -/
def Vs : Matrix (SymIdx d s) (SymIdx d s) ℂ := (symJ d s)ᴴ * cj (symJ d s)

lemma symJ_Vs : symJ d s * Vs d s = cj (symJ d s) := by
  rw [Vs, ← Matrix.mul_assoc]
  conv_rhs => rw [← Matrix.one_mul (cj (symJ d s))]
  apply mul_eq_of_cols
  intro l
  rw [one_mulVec, ← mulVec_mulVec]
  let v : EuclideanSpace ℂ (Cfg d s) := WithLp.toLp 2 (fun w => cj (symJ d s) w l)
  have hv : v
      ∈ symSub d s := by
    intro σ w
    exact congrArg (fun z : ℂ => star z) ((symBasis d s l).2 σ w)
  exact symJ_mulVec_conj (v := v) hv

lemma Vs_unitary : (Vs d s)ᴴ * Vs d s = 1 := by
  have h1 : (Vs d s)ᴴ * Vs d s = (cj (symJ d s))ᴴ * (symJ d s * Vs d s) := by
    unfold Vs; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [h1, symJ_Vs, ← cj_conjTranspose, ← cj_mul, symJ_conj_mul, cj_one]

lemma Vs_unitary' : Vs d s * (Vs d s)ᴴ = 1 := mul_eq_one_comm.mp Vs_unitary

lemma Gfull_cj (a b : Fin d) : cj (Gfull d s a b) = Gfull d s a b := by
  unfold Gfull; rw [cj_sum]; simp only [cj_loc, cj_eu]

lemma symG_cj (a b : Fin d) : cj (symG (s := s) a b) = (Vs d s)ᴴ * symG a b * Vs d s := by
  unfold symG
  rw [cj_mul, cj_mul, cj_conjTranspose, Gfull_cj, ← symJ_Vs, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma cj_auxHom {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix α α ℂ) : cj (auxHom α β M) = auxHom α β (cj M) := by
  rw [auxHom_apply, auxHom_apply, cj_kron, cj_one]

lemma cj_siteHom {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Y : Matrix β β ℂ) : cj (siteHom α β Y) = siteHom α β (cj Y) := by
  rw [siteHom_apply, siteHom_apply, cj_kron, cj_one]

lemma ptrA_cj {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) :
    ptrA (cj M) = cj (ptrA M) := by
  ext c c'; simp [ptrA, cj_apply, star_sum]

variable {r : ℕ}

/-- `κ(M) = V \bar M V^*` on `Aux_s ⊗ (ℂ^d)^{⊗r}`: an antilinear ring automorphism fixing the
auxiliary generators and conjugating the site operators. -/
def kap (M : Matrix (Big d s r) (Big d s r) ℂ) : Matrix (Big d s r) (Big d s r) ℂ :=
  auxHom (SymIdx d s) (Cfg d r) (Vs d s) * cj M * auxHom (SymIdx d s) (Cfg d r) (Vs d s)ᴴ

lemma aux_Vs_inv : auxHom (SymIdx d s) (Cfg d r) (Vs d s)ᴴ * auxHom (SymIdx d s) (Cfg d r) (Vs d s)
    = 1 := by rw [← map_mul, Vs_unitary, map_one]

lemma aux_Vs_inv' : auxHom (SymIdx d s) (Cfg d r) (Vs d s) * auxHom (SymIdx d s) (Cfg d r) (Vs d s)ᴴ
    = 1 := by rw [← map_mul, Vs_unitary', map_one]

lemma kap_mul (M N : Matrix (Big d s r) (Big d s r) ℂ) : kap (M * N) = kap M * kap N := by
  unfold kap
  rw [cj_mul]
  calc auxHom (SymIdx d s) (Cfg d r) (Vs d s) * (cj M * cj N) * auxHom _ _ (Vs d s)ᴴ
      = auxHom (SymIdx d s) (Cfg d r) (Vs d s) * cj M
          * (auxHom _ _ (Vs d s)ᴴ * auxHom (SymIdx d s) (Cfg d r) (Vs d s)) * cj N
          * auxHom _ _ (Vs d s)ᴴ := by rw [aux_Vs_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma kap_add (M N : Matrix (Big d s r) (Big d s r) ℂ) : kap (M + N) = kap M + kap N := by
  unfold kap; rw [cj_add, Matrix.mul_add, Matrix.add_mul]

lemma kap_sub (M N : Matrix (Big d s r) (Big d s r) ℂ) : kap (M - N) = kap M - kap N := by
  unfold kap; rw [cj_sub, Matrix.mul_sub, Matrix.sub_mul]

lemma kap_smul (c : ℂ) (M : Matrix (Big d s r) (Big d s r) ℂ) : kap (c • M) = star c • kap M := by
  unfold kap; rw [cj_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma kap_one : kap (1 : Matrix (Big d s r) (Big d s r) ℂ) = 1 := by
  unfold kap; rw [cj_one, Matrix.mul_one, aux_Vs_inv']

lemma kap_sum {ι : Type*} (t : Finset ι) (f : ι → Matrix (Big d s r) (Big d s r) ℂ) :
    kap (∑ i ∈ t, f i) = ∑ i ∈ t, kap (f i) := by
  unfold kap; rw [cj_sum, Finset.mul_sum, Finset.sum_mul]

lemma kap_conjTranspose (M : Matrix (Big d s r) (Big d s r) ℂ) : kap Mᴴ = (kap M)ᴴ := by
  unfold kap
  rw [cj_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_auxHom,
    conjTranspose_auxHom, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

lemma kap_auxHom_symG (a b : Fin d) :
    kap (auxHom (SymIdx d s) (Cfg d r) (symG a b)) = auxHom (SymIdx d s) (Cfg d r) (symG a b) := by
  unfold kap
  rw [cj_auxHom, symG_cj, ← map_mul, ← map_mul]
  congr 1
  calc Vs d s * ((Vs d s)ᴴ * symG a b * Vs d s) * (Vs d s)ᴴ
      = (Vs d s * (Vs d s)ᴴ) * symG a b * (Vs d s * (Vs d s)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = symG a b := by rw [Vs_unitary', Matrix.one_mul, Matrix.mul_one]

lemma kap_siteHom (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    kap (siteHom (SymIdx d s) (Cfg d r) Y) = siteHom (SymIdx d s) (Cfg d r) (cj Y) := by
  unfold kap
  rw [cj_siteHom, aux_site_comm, Matrix.mul_assoc, aux_Vs_inv', Matrix.mul_one]

lemma kap_Xop (j : Fin r) :
    kap (Xop (Lc d s r) ((Fc d s r).U j)) = Xop (Lc d s r) ((Fc d s r).U j) := by
  unfold Xop MU.blk
  rw [kap_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [kap_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kap_mul]; dsimp only
  rw [Fc_L_g, Fc_U_E, kap_auxHom_symG, kap_siteHom, cj_loc, cj_eu]

/-- The zero-rapidity gate is `i` times a `κ`-real matrix: `κ(R) = -R`. -/
lemma kap_Rg (j : Fin r) : kap ((symGate (d := d) s 0).Rg j) = -(symGate s 0).Rg j := by
  rw [Rg_eq_Rop]; unfold Rop Zop
  rw [kap_smul, kap_add, kap_smul, kap_smul, kap_one, kap_sub, kap_smul, kap_one, kap_Xop]
  simp only [Complex.ofReal_zero, star_zero, zero_smul, zero_add, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, map_div₀, map_sub, map_natCast, map_one, map_ofNat]
  rw [neg_smul, smul_neg, ← smul_neg]

lemma kap_Uk : ∀ k : ℕ, kap ((symGate (d := d) s 0).Uk (r := r) k) = (symGate s 0).Uk k ∨
    kap ((symGate (d := d) s 0).Uk (r := r) k) = -(symGate s 0).Uk k
  | 0 => Or.inl kap_one
  | k + 1 => by
    by_cases hk : k < r
    · rw [(symGate _ 0).Uk_succ hk, kap_mul, kap_Rg]
      rcases kap_Uk k with h | h
      · right; rw [h, neg_mul]
      · left; rw [h, neg_mul_neg]
    · have e : (symGate (d := d) s 0).Uk (r := r) (k + 1) = (symGate s 0).Uk k := by
        show (if h : k < r then _ else _) = _; rw [dif_neg hk]
      rw [e]; exact kap_Uk k

lemma ptrA_kap (M : Matrix (Big d s r) (Big d s r) ℂ) : ptrA (kap M) = cj (ptrA M) := by
  have h := Vptr_aux_conj (d := d) (s := s) (r := r) Vs_unitary' (cj M)
  rw [Vptr_eq, Vptr_eq] at h
  rw [kap, siteHom_injective h, ptrA_cj]

lemma conj_sandwich_of_kap {U X : Matrix (Big d s r) (Big d s r) ℂ} (hU : kap U = U ∨ kap U = -U) :
    (kap U)ᴴ * X * kap U = Uᴴ * X * U := by
  rcases hU with h | h <;> rw [h]
  simp [conjTranspose_neg]

lemma conj_sandwich_of_kap' {U X : Matrix (Big d s r) (Big d s r) ℂ} (hU : kap U = U ∨ kap U = -U) :
    kap U * X * (kap U)ᴴ = U * X * Uᴴ := by
  rcases hU with h | h <;> rw [h]
  simp [conjTranspose_neg]

/-- `𝒯_I(\bar Y) = \overline{𝒯_I Y}` at zero rapidity. -/
lemma TcU_cj (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : (symGate s 0).TcU (cj Y) = cj ((symGate s 0).TcU Y) := by
  unfold Kpz.Rows.Gate.TcU
  rw [← ptrA_kap, kap_mul, kap_mul, kap_conjTranspose, kap_siteHom, ← Kpz.Rows.Gate.Uk_eq_Ug,
    conj_sandwich_of_kap (kap_Uk r)]

lemma TcA_cj (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : (symGate s 0).TcA (cj Y) = cj ((symGate s 0).TcA Y) := by
  unfold Kpz.Rows.Gate.TcA
  rw [← ptrA_kap, kap_mul, kap_mul, kap_conjTranspose, kap_siteHom, ← Kpz.Rows.Gate.Uk_eq_Ug,
    conj_sandwich_of_kap' (kap_Uk r)]

lemma TcU_conjTranspose (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcU Yᴴ = ((symGate s u).TcU Y)ᴴ := by
  unfold Kpz.Rows.Gate.TcU
  rw [ptrA_conjTranspose]
  refine congrArg ptrA ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_siteHom, Matrix.mul_assoc]

lemma TcA_conjTranspose (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcA Yᴴ = ((symGate s u).TcA Y)ᴴ := by
  unfold Kpz.Rows.Gate.TcA
  rw [ptrA_conjTranspose]
  refine congrArg ptrA ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_siteHom, Matrix.mul_assoc]

/-! ### Covariance under `g^{⊗r}` -/

variable {g : Matrix (Fin d) (Fin d) ℂ}

lemma GA_conjTranspose (g : Matrix (Fin d) (Fin d) ℂ) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ)ᴴ = GA gᴴ := by
  unfold GA; rw [conjTranspose_kron, rhoA_conjTranspose, tp_conjTranspose]

/-- The gate at any rapidity commutes with `ρ(g) ⊗ g^{⊗r}` (as `GA_R` at `u = 0`). -/
lemma GA_comm_Rg (hg : g * gᴴ = 1) (u : ℝ) (j : Fin r) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (symGate s u).Rg j = (symGate s u).Rg j * GA g := by
  have h1 : (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (symGate s u).Rg j * GA gᴴ = (symGate s u).Rg j := by
    rw [Rg_eq_Rop]; unfold Rop Zop
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, GA_inv hg, GA_X hg]
  calc (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (symGate s u).Rg j
      = GA g * (symGate s u).Rg j * (GA gᴴ * GA g) := by rw [GA_inv' hg, Matrix.mul_one]
    _ = (GA g * (symGate s u).Rg j * GA gᴴ) * GA g := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1]

lemma GA_comm_Ug (hg : g * gᴴ = 1) (u : ℝ) :
    (GA g : Matrix (Big d s r) (Big d s r) ℂ) * (symGate s u).Ug = (symGate s u).Ug * GA g := by
  unfold Kpz.Rows.Gate.Ug
  refine (Commute.list_prod_right _ _ fun y hy => ?_).eq
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  exact GA_comm_Rg hg u j

lemma GAinv_comm_Ug (hg : g * gᴴ = 1) (u : ℝ) :
    (GA gᴴ : Matrix (Big d s r) (Big d s r) ℂ) * (symGate s u).Ug = (symGate s u).Ug * GA gᴴ := by
  have hg' : gᴴ * gᴴᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hg
  exact GA_comm_Ug hg' u

lemma ptrA_GA (hg : g * gᴴ = 1) (M : Matrix (Big d s r) (Big d s r) ℂ) :
    ptrA ((GA g : Matrix (Big d s r) (Big d s r) ℂ) * M * GA gᴴ) = tp g * ptrA M * tp gᴴ := by
  have e1 : (GA g : Matrix (Big d s r) (Big d s r) ℂ)
      = auxHom (SymIdx d s) (Cfg d r) (rhoA g) * Gs g := by
    unfold GA Gs; rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul]
  have e2 : (GA gᴴ : Matrix (Big d s r) (Big d s r) ℂ)
      = Gs gᴴ * auxHom (SymIdx d s) (Cfg d r) (rhoA g)ᴴ := by
    unfold GA Gs; rw [rhoA_conjTranspose, auxHom_apply, siteHom_apply, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul]
  have e : (GA g : Matrix (Big d s r) (Big d s r) ℂ) * M * GA gᴴ
      = auxHom (SymIdx d s) (Cfg d r) (rhoA g) * (Gs g * M * Gs gᴴ)
        * auxHom (SymIdx d s) (Cfg d r) (rhoA g)ᴴ := by
    rw [e1, e2]; simp only [Matrix.mul_assoc]
  apply siteHom_injective (α := SymIdx d s)
  rw [← Vptr_eq, e, Vptr_aux_conj (rhoA_unitary hg), Vptr_site_conj, Vptr_eq]
  unfold Gs; rw [map_mul, map_mul]

/-- `U(d)` covariance of the finite channel at any rapidity (lem:lax-algebra(iii)). -/
lemma TcU_tp (hg : g * gᴴ = 1) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcU (tp g * Y * tp gᴴ) = tp g * (symGate s u).TcU Y * tp gᴴ := by
  unfold Kpz.Rows.Gate.TcU
  rw [← GA_site hg, ← ptrA_GA hg]
  have h1 : ((symGate (d := d) s u).Ug (r := r))ᴴ * GA g = GA g * ((symGate s u).Ug)ᴴ := by
    have := congrArg conjTranspose (GAinv_comm_Ug (s := s) (r := r) hg u)
    simpa only [conjTranspose_mul, GA_conjTranspose, conjTranspose_conjTranspose] using this
  have h2 := GAinv_comm_Ug (s := s) (r := r) hg u
  refine congrArg ptrA ?_
  calc ((symGate s u).Ug)ᴴ * (GA g * siteHom (SymIdx d s) (Cfg d r) Y * GA gᴴ) * (symGate s u).Ug
      = (((symGate s u).Ug)ᴴ * GA g) * siteHom (SymIdx d s) (Cfg d r) Y * (GA gᴴ * (symGate s u).Ug) := by
        simp only [Matrix.mul_assoc]
    _ = (GA g * ((symGate s u).Ug)ᴴ) * siteHom (SymIdx d s) (Cfg d r) Y * ((symGate s u).Ug * GA gᴴ) := by rw [h1, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

lemma TcA_tp (hg : g * gᴴ = 1) (u : ℝ) (Y : Matrix (Cfg d r) (Cfg d r) ℂ) :
    (symGate s u).TcA (tp g * Y * tp gᴴ) = tp g * (symGate s u).TcA Y * tp gᴴ := by
  unfold Kpz.Rows.Gate.TcA
  rw [← GA_site hg, ← ptrA_GA hg]
  have h1 := GA_comm_Ug (s := s) (r := r) hg u
  have h2 : ((symGate (d := d) s u).Ug (r := r))ᴴ * GA gᴴ = GA gᴴ * ((symGate s u).Ug)ᴴ := by
    have := congrArg conjTranspose h1
    simpa only [conjTranspose_mul, GA_conjTranspose] using this
  refine congrArg ptrA ?_
  calc (symGate s u).Ug * (GA g * siteHom (SymIdx d s) (Cfg d r) Y * GA gᴴ) * ((symGate s u).Ug)ᴴ
      = ((symGate s u).Ug * GA g) * siteHom (SymIdx d s) (Cfg d r) Y * (GA gᴴ * ((symGate s u).Ug)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = (GA g * (symGate s u).Ug) * siteHom (SymIdx d s) (Cfg d r) Y * (((symGate s u).Ug)ᴴ * GA gᴴ) := by
        rw [h1, h2]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- The zero-rapidity channel preserves `MatR`. -/
lemma matR_TcU {Y : Matrix (Cfg d r) (Cfg d r) ℂ} (hM : MatR Y) : MatR ((symGate s 0).TcU Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← TcU_cj, hM.1, ← neg_one_smul ℂ Y, Kpz.Rows.Gate.TcU_smul, neg_one_smul]
  · rw [← TcU_conjTranspose, hM.2.1]
  · rw [← TcU_tp Zc_unitary 0, hM.2.2]

lemma matR_TcA {Y : Matrix (Cfg d r) (Cfg d r) ℂ} (hM : MatR Y) : MatR ((symGate s 0).TcA Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← TcA_cj, hM.1, ← neg_one_smul ℂ Y, Kpz.Rows.Gate.TcA_smul, neg_one_smul]
  · rw [← TcA_conjTranspose, hM.2.1]
  · rw [← TcA_tp Zc_unitary 0, hM.2.2]

end Aux

/-! ### Rows preserve `ℛ'` -/

theorem Trow_mem_Rset_of_Iic {t : ℕ} {Y : Hs d} (hY : Y ∈ Rset) {c : ℤ} (hc : Y ∈ HL (Set.Iic c)) :
    (symGate t 0).Trow Y ∈ Rset := by
  intro w
  have hw := suppIn_box w (N := Setting.bd w + c.natAbs + 1) (by omega)
  have hx : Y ∈ HL (Set.Iic (-((Setting.bd w + c.natAbs + 1 : ℕ) : ℤ)
      + ((2 * (Setting.bd w + c.natAbs + 1) + 1 : ℕ) : ℤ) - 1)) :=
    HL_mono (fun y hy => by simp only [Set.mem_Iic] at hy ⊢; omega) hc
  refine relAt_of_matR ?_ hw
  rw [(symGate _ 0).toMat_Trow hx]
  exact matR_TcU (matR_toMat hY _ _)

theorem TrowA_mem_Rset_of_Ici {t : ℕ} {Y : Hs d} (hY : Y ∈ Rset) {c : ℤ} (hc : Y ∈ HL (Set.Ici c)) :
    (symGate t 0).TrowA Y ∈ Rset := by
  intro w
  have hw := suppIn_box w (N := Setting.bd w + c.natAbs + 1) (by omega)
  have hx : Y ∈ HL (Set.Ici (-((Setting.bd w + c.natAbs + 1 : ℕ) : ℤ))) :=
    HL_mono (fun y hy => by simp only [Set.mem_Ici] at hy ⊢; omega) hc
  refine relAt_of_matR ?_ hw
  rw [(symGate _ 0).toMat_TrowA hx]
  exact matR_TcA (matR_toMat hY _ _)

/-- lem:reality: the zero-rapidity rows map `ℛ'` into itself. -/
theorem Trow_mem_Rset {t : ℕ} {Y : Hs d} (hY : Y ∈ Rset) : (symGate t 0).Trow Y ∈ Rset :=
  isClosed_Rset.mem_of_tendsto ((((symGate t 0).Trow).continuous.tendsto Y).comp (tendsto_EL_box Y))
    (Eventually.of_forall fun _ => Trow_mem_Rset_of_Iic (EL_mem_Rset hY _)
      (HL_mono (Iv_subset_Iic _ _) (EL_mem _ _)))

/-- lem:reality: the adjoint rows map `ℛ'` into itself. -/
theorem TrowA_mem_Rset {t : ℕ} {Y : Hs d} (hY : Y ∈ Rset) : (symGate t 0).TrowA Y ∈ Rset :=
  isClosed_Rset.mem_of_tendsto ((((symGate t 0).TrowA).continuous.tendsto Y).comp (tendsto_EL_box Y))
    (Eventually.of_forall fun _ => TrowA_mem_Rset_of_Ici (EL_mem_Rset hY _)
      (HL_mono (Iv_subset_Ici _ _) (EL_mem _ _)))

/-- **lem:reality**, with `ℛ'` in place of `ℛ` (see the module docstring): for `q`
real diagonal, `𝗑 ∈ ℛ'`; `T_t`, `T_t^*` and every `E_Λ` map `ℛ'` into itself; `ℛ'` is a closed
real subspace of `ℋ_0`; and its elements have no one-site part at any site. -/
theorem lem_reality {q : Matrix (Fin d) (Fin d) ℂ} (hqd : q.IsDiag) (hqr : cj q = q) :
    xv q ∈ Rset ∧
    (∀ (t : ℕ) (Y : Hs d), Y ∈ Rset → (symGate t 0).Trow Y ∈ Rset) ∧
    (∀ (t : ℕ) (Y : Hs d), Y ∈ Rset → (symGate t 0).TrowA Y ∈ Rset) ∧
    (∀ (Λ : Set ℤ) (Y : Hs d), Y ∈ Rset → EL Λ Y ∈ Rset) ∧
    IsClosed (Rset (d := d)) ∧
    (∀ (Y Y' : Hs d) (c : ℝ), Y ∈ Rset → Y' ∈ Rset → Y + (c : ℂ) • Y' ∈ Rset) ∧
    (∀ Y : Hs d, Y ∈ Rset → Y ∈ H0 ∧ ∀ x : ℤ, NoOneSite x Y) :=
  ⟨xv_mem_Rset hqd hqr, fun _ _ h => Trow_mem_Rset h, fun _ _ h => TrowA_mem_Rset h,
    fun Λ _ h => EL_mem_Rset h Λ, isClosed_Rset,
    fun _ _ c h h' => add_mem_Rset h (smul_mem_Rset h' c),
    fun _ h => ⟨Rset_le_H0 h, noOneSite_of_Rset h⟩⟩

/-! ### prop:localize-products with `O ∈ ℛ'` -/

lemma rowStable_Rset : RowStable (symFam d) (Rset (d := d)) := by
  refine ⟨fun t Λ Y hY => EL_mem_Rset (Trow_mem_Rset hY) Λ,
    fun t Λ Y hY => EL_mem_Rset (TrowA_mem_Rset hY) Λ, fun N f hf => ?_⟩
  have e : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [e]
  exact smul_mem_Rset (sum_mem_Rset _ hf) _

/-- **prop:localize-products** for `𝗑`, `ℋ` part, with `O ∈ ℛ'` (hence
`O ∈ ℋ_0` with no one-site part at any site), under the hypothesis prop:absorption and for `q`
real diagonal, traceless and nonzero (lem:reality). -/
theorem localize_products_R (hd : 2 ≤ d) :
    ∃ Cloc : ℝ, 0 < Cloc ∧ ∀ (G : List (ℕ × ℕ)) (β Υ : ℕ), Valid G → 1 ≤ β → 3 ≤ Υ →
      cost G ≤ Υ → (∀ p ∈ G, p.1 ≤ Υ) → ∀ q : Matrix (Fin d) (Fin d) ℂ, q.IsDiag → cj q = q →
      q ≠ 0 → trace q = 0 →
      ∃ (a : ℤ) (R : ℕ) (O : Hs d), 2 ≤ R ∧
        (R : ℝ) ≤ max 2 (Cloc * β * Real.log Υ ^ 2 * (1 + cost G)) ∧ O ∈ HL (Iv a R) ∧
        O ∈ Rset ∧ O ∈ H0 ∧ (∀ x : ℤ, NoOneSite x O) ∧
        ‖ContinuousLinearMap.adjoint (prodOp (fun s => (symGate s 0).Trow) G)
            (prodOp (fun s => (symGate s 0).Trow) G (xv q)) - O‖ ≤ ((Υ : ℝ) ^ β)⁻¹ := by
  obtain ⟨C, c, hC, hc, hB⟩ := absorption hd
  obtain ⟨Cloc, hCloc, h⟩ := localize_products_S rowStable_Rset hB symFam_skew hC hc
  refine ⟨Cloc, hCloc, fun G β Υ hG hβ hΥ hcost hs q hqd hqr hq0 hq => ?_⟩
  obtain ⟨a, R, O, h1, h2, h3, h4, h5⟩ := h G β Υ hG hβ hΥ hcost hs (xv q) (emb_mem 0 _)
    (norm_xv (conjTranspose_of_diag_real hqd hqr) hq0 hq).le (xv_mem_Rset hqd hqr)
  exact ⟨a, R, O, h1, h2, h3, h4, Rset_le_H0 h4, noOneSite_of_Rset h4, h5⟩

end Kpz.Rows
