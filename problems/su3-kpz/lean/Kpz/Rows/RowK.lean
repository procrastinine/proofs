import Kpz.Fibre.Fields
import Kpz.Rows.Row
import Kpz.LaxFamily.Chain

/-!
# Rows of a Lax family commute with the dynamics (lem:row-K)

lem:row-K for the rows of an arbitrary unitary gate `R` on `Aux ⊗ ℂ^d` that
satisfies the three properties used in its proof:

* the Sutherland relation (R2) of def:lax-family, divided by `u² + W_s`:
  `i[h_23, R_13 R_12] = w (R_12 - R_13)` on `Aux ⊗ V ⊗ V` with a real `w`
  (`w = (u² + W_s)^{-1/2}` for `R = R_s(u)`);
* `R + R^* ∈ ℂ·1` (for `R_s(u)`: `2u/√(u² + W_s)`, since `Z_s` is Hermitian);
* `τ_site(R) ∈ ℂ·1` (for `R_s(u)`: `(u + ic_s)/√(u² + W_s)`, since `τ_site(Z_s) = c_s`).

These are bundled as `SuthGate G η` for a gate `G` and the bond `η` of the chain.

* `th2`: the algebra embedding of `Aux ⊗ V ⊗ V` into `Aux ⊗ (ℂ^d)^{⊗L}` at two sites, and
  `suth_frame`, the Sutherland relation at the bond `(o, o+1)` of a frame.
* `tel_full`: **eq:telescoping** in a frame of `L = n+1` sites,
  `i[H_Λ, U] = w (R_n^* U - U R_0^*)` with `U = R_n ⋯ R_0`.
* `core_trace`, `pair_TcU`: the finite-volume identity
  `⟨[H_Λ, F], 𝒯 O⟩ = ⟨F, 𝒯 [H_Λ, O]⟩` when `F`, `O` act trivially on the boundary sites
  (the computation in the proof of lem:row-K).
* `inner_K_Trow`, `Trow_U`, `TrowA_U`: **lem:row-K**, `T U_t = U_t T` for the infinite row.
* `Tf_Uf`, `Tf_Pk`: the fibre rows commute with the fibre dynamics and with its spectral
  projections (the fields `TP_comm`, `TuP_comm` of `LFibre`, and the hypothesis of the window
  bound `Bond.ward_fib`).
* `laxGate`, `suthGate_lax`: the gate `R_s(u)` of a Lax family satisfies `SuthGate` with the
  bond `bondOf S` of the setting, from (R1) and (R2).

The manuscript's intermediate statements "`T` maps `𝒜_loc` into `D(K)`" and "`T` commutes with the
spectral projections of `K`" are replaced, as in Part I, by the pairing identity and the
commutation with the unitary group (the double-series lemma `AnalyticGen.intertwine`), followed by
the commutation with the spectral projections of the fibre dynamics (`SpecRes.comm`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Matrix Finset Kpz.Lax
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound Kpz.Fibre Kpz.LaxFamily Kpz.Setting

open Kpz.LaxFamily

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ} [NeZero d]

/-! ### Two sites at once -/

/-- `α × (ℂ^d)^{⊗r} ≃ (α × (ℂ^d ⊗ ℂ^d)) × (the other sites)`, splitting off sites `o ≠ o'`. -/
def eTwo (α : Type) (o o' : Fin r) (hoo : o ≠ o') :
    α × Cfg d r ≃ (α × (Fin d × Fin d)) × ({i : Fin r // i ≠ o ∧ i ≠ o'} → Fin d) where
  toFun p := ((p.1, (p.2 o, p.2 o')), fun i => p.2 i.1)
  invFun q := (q.1.1, fun i => if h : i = o then q.1.2.1 else
    if h' : i = o' then q.1.2.2 else q.2 ⟨i, h, h'⟩)
  left_inv := by
    rintro ⟨a, c⟩
    simp only [Prod.mk.injEq, true_and]
    funext i
    by_cases h : i = o
    · subst h; simp
    · by_cases h' : i = o'
      · subst h'; simp [h]
      · simp [h, h']
  right_inv := by
    rintro ⟨⟨a, x, y⟩, g⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
    · simp
    · simp [hoo.symm]
    · funext i
      simp [i.2.1, i.2.2]

/-- Operators on `Aux ⊗ V ⊗ V` placed at the sites `o, o'` of `Aux ⊗ (ℂ^d)^{⊗r}`. -/
def th2 (o o' : Fin r) (hoo : o ≠ o') :
    Matrix (α × (Fin d × Fin d)) (α × (Fin d × Fin d)) ℂ →ₐ[ℂ]
      Matrix (α × Cfg d r) (α × Cfg d r) ℂ :=
  Kpz.Rows.Finite.embA (eTwo α o o' hoo)

lemma th2_apply {o o' : Fin r} (hoo : o ≠ o')
    (M : Matrix (α × (Fin d × Fin d)) (α × (Fin d × Fin d)) ℂ) (a a' : α) (c c' : Cfg d r) :
    th2 o o' hoo M (a, c) (a', c')
      = M (a, (c o, c o')) (a', (c' o, c' o'))
        * if (fun i : {i : Fin r // i ≠ o ∧ i ≠ o'} => c i.1) = (fun i => c' i.1) then 1 else 0 :=
  Kpz.Rows.Finite.embA_apply _ _ _ _

lemma rest_iff {o o' : Fin r} (c c' : Cfg d r) :
    ((fun i : {i : Fin r // i ≠ o ∧ i ≠ o'} => c i.1) = fun i => c' i.1)
      ↔ ∀ i, i ≠ o → i ≠ o' → c i = c' i := by
  constructor
  · intro h i h1 h2; exact congrFun h ⟨i, h1, h2⟩
  · intro h; funext i; exact h i.1 i.2.1 i.2.2

lemma upd_iff (c c' : Cfg d r) (j : Fin r) :
    c' = Function.update c j (c' j) ↔ ∀ i, i ≠ j → c i = c' i := by
  constructor
  · intro h i hi
    have := congrFun h i
    rw [Function.update_of_ne hi] at this
    exact this.symm
  · intro h
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact (h i hi).symm

lemma th2_emb12 {o o' : Fin r} (hoo : o ≠ o') (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    th2 o o' hoo (emb12 (κ' := Fin d) X) = thA o X := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [th2_apply, thA_apply]
  simp only [thF, emb12, Matrix.of_apply]
  by_cases h : ∀ i, i ≠ o → c i = c' i
  · rw [if_pos ((upd_iff c c' o).2 h), if_pos (h o' hoo.symm),
      if_pos ((rest_iff c c').2 fun i h1 _ => h i h1)]
    ring
  · rw [if_neg (fun h' => h ((upd_iff c c' o).1 h'))]
    by_cases h2 : c o' = c' o'
    · rw [if_pos h2, if_neg]
      · ring
      · intro hr
        apply h
        intro i hi
        by_cases hi' : i = o'
        · subst hi'; exact h2
        · exact (rest_iff c c').1 hr i hi hi'
    · rw [if_neg h2]; ring

lemma th2_emb13 {o o' : Fin r} (hoo : o ≠ o') (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    th2 o o' hoo (emb13 (κ := Fin d) X) = thA o' X := by
  ext ⟨a, c⟩ ⟨a', c'⟩
  rw [th2_apply, thA_apply]
  simp only [thF, emb13, Matrix.of_apply]
  by_cases h : ∀ i, i ≠ o' → c i = c' i
  · rw [if_pos ((upd_iff c c' o').2 h), if_pos (h o hoo),
      if_pos ((rest_iff c c').2 fun i _ h2 => h i h2)]
    ring
  · rw [if_neg (fun h' => h ((upd_iff c c' o').1 h'))]
    by_cases h2 : c o = c' o
    · rw [if_pos h2, if_neg]
      · ring
      · intro hr
        apply h
        intro i hi
        by_cases hi' : i = o
        · subst hi'; exact h2
        · exact (rest_iff c c').1 hr i hi' hi
    · rw [if_neg h2]; ring

lemma emb23_kron (A B : Matrix (Fin d) (Fin d) ℂ) :
    (emb23 (ι := α) (A ⊗ₖ B))
      = emb12 (κ' := Fin d) (siteHom α (Fin d) A) * emb13 (κ := Fin d) (siteHom α (Fin d) B) := by
  ext ⟨a, y, z⟩ ⟨a', y', z'⟩
  simp only [emb23, emb12, emb13, Matrix.of_apply, Matrix.mul_apply, siteHom_apply,
    kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]

lemma emb23_sum' {β : Type*} (t : Finset β) (f : β → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (emb23 (ι := α) (∑ i ∈ t, f i)) = ∑ i ∈ t, emb23 (f i) := by
  ext p p'
  simp only [emb23, Matrix.of_apply, Matrix.sum_apply, Finset.mul_sum]

lemma emb23_smul' (z : ℂ) (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (emb23 (ι := α) (z • h)) = z • emb23 h := by
  ext p p'
  simp only [emb23, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma toCfg_sum {β : Type*} (t : Finset β) (f : β → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    toCfg (∑ i ∈ t, f i) = ∑ i ∈ t, toCfg (f i) := by
  ext c c'
  simp only [toCfg_apply, Matrix.sum_apply]

lemma th2_emb23_aux_site {o : ℕ} (hL : o + 2 ≤ r) (b : ℤ) (M Y : Matrix (Fin d) (Fin d) ℂ) :
    th2 ⟨o, by omega⟩ ⟨o + 1, hL⟩ (by simp)
        (emb23 (ι := α) (auxHom (Fin d) (Fin d) M * siteHom (Fin d) (Fin d) Y))
      = siteHom α (Cfg d r)
          (padL d b r o 2 (toCfg (auxHom (Fin d) (Fin d) M * siteHom (Fin d) (Fin d) Y))) := by
  have e : auxHom (Fin d) (Fin d) M * siteHom (Fin d) (Fin d) Y = M ⊗ₖ Y := by
    rw [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [toCfg_mul, auxHom_apply, siteHom_apply, toCfg_kron_one, toCfg_one_kron, ← auxHom_apply,
    ← siteHom_apply, e, emb23_kron, map_mul, th2_emb12, th2_emb13, thA_site, thA_site, ← map_mul]
  congr 1
  rw [← padL_tp2 (d := d) hL b M Y]
  rfl

/-- The bond `h_23` placed at the sites `o, o+1` of a frame is the frame operator of `h`. -/
lemma th2_emb23 {o : ℕ} (hL : o + 2 ≤ r) (b : ℤ) (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    th2 ⟨o, by omega⟩ ⟨o + 1, hL⟩ (by simp) (emb23 (ι := α) h)
      = siteHom α (Cfg d r) (padL d b r o 2 (toCfg h)) := by
  conv_lhs => rw [Kpz.Rows.Finite.kron_decomp h]
  conv_rhs => rw [Kpz.Rows.Finite.kron_decomp h]
  simp only [emb23_sum', emb23_smul', toCfg_sum, toCfg_smul, map_sum, map_smul,
    th2_emb23_aux_site hL b]

/-! ### The gates of a Lax family, abstractly -/

/-- The properties of a gate used in lem:row-K: the Sutherland relation (R2)
divided by `u² + W_s`, with the bond `η` of the chain (`η.h` is the bond `h` on `V ⊗ V`
reindexed); `R + R^*` scalar; `τ_site(R)` scalar. -/
structure SuthGate (G : Gate α d) (η : Bond d) : Prop where
  sutherland : ∃ (h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (w : ℝ), η.h = toCfg h ∧
    Complex.I • (emb23 (ι := α) h * (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R)
        - (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R) * emb23 h)
      = (w : ℂ) • (emb12 (κ' := Fin d) G.R - emb13 (κ := Fin d) G.R)
  real_part : ∃ s0 : ℂ, G.R + G.Rᴴ = s0 • 1
  site_trace : ∃ a : ℂ, ptrS G.R = a • 1

namespace Gate

variable (G : Gate α d) (η : Bond d)

lemma bondF_eq_padL (b : ℤ) {L o : ℕ} (hL : o + 2 ≤ L) :
    η.bondF b L (b + o) = padL d b L o 2 η.h := by
  unfold Bond.bondF
  rw [dif_pos ⟨by omega, by omega⟩, show (b + (o : ℤ) - b).toNat = o by omega]

lemma bondF_eq_zero (b : ℤ) {L o : ℕ} (hL : ¬ o + 2 ≤ L) : η.bondF b L (b + o) = 0 := by
  unfold Bond.bondF
  rw [dif_neg (by omega)]

/-- The Sutherland relation at the bond `(o, o+1)` of a frame:
`i[h_{o,o+1}, R_{o+1} R_o] = w (R_o - R_{o+1})`. -/
lemma suth_frame {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {w : ℝ} (hη : η.h = toCfg h)
    (hS : Complex.I • (emb23 (ι := α) h * (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R)
        - (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R) * emb23 h)
      = (w : ℂ) • (emb12 (κ' := Fin d) G.R - emb13 (κ := Fin d) G.R))
    (b : ℤ) {L o : ℕ} (hL : o + 2 ≤ L) :
    Complex.I • (siteHom α (Cfg d L) (η.bondF b L (b + o))
          * (G.Rg ⟨o + 1, hL⟩ * G.Rg ⟨o, by omega⟩)
        - (G.Rg ⟨o + 1, hL⟩ * G.Rg ⟨o, by omega⟩) * siteHom α (Cfg d L) (η.bondF b L (b + o)))
      = (w : ℂ) • (G.Rg ⟨o, by omega⟩ - G.Rg ⟨o + 1, hL⟩) := by
  have h2 := congrArg (th2 (α := α) (⟨o, by omega⟩ : Fin L) ⟨o + 1, hL⟩ (by simp)) hS
  simp only [map_smul, map_sub, map_mul, th2_emb12, th2_emb13, th2_emb23 hL b] at h2
  rw [bondF_eq_padL η b hL, hη]
  exact h2

lemma comm_bond_Rg (b : ℤ) {L : ℕ} (o : ℕ) (j : Fin L) (h1 : (j : ℕ) ≠ o) (h2 : (j : ℕ) ≠ o + 1) :
    Commute (siteHom α (Cfg d L) (η.bondF b L (b + o))) (G.Rg j) ∧
      Commute (siteHom α (Cfg d L) (η.bondF b L (b + o))) (G.Rg j)ᴴ :=
  G.commute_siteHom_Rg (fun a c => η.comm_bondF b (b + o) j (by omega) (by omega) a c)

lemma tel_step {m : Type*} [Fintype m] [DecidableEq m] {A B P Q V Z : Matrix m m ℂ} {w : ℂ}
    (hAP : A * P = P * A) (hBV : B * V = V * B) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
    (ih : Complex.I • (A * (Q * V) - Q * V * A) = w • (Qᴴ * (Q * V) - Q * V * Z))
    (hS : Complex.I • (B * (P * Q) - P * Q * B) = w • (Q - P)) :
    Complex.I • ((A + B) * (P * (Q * V)) - P * (Q * V) * (A + B))
      = w • (Pᴴ * (P * (Q * V)) - P * (Q * V) * Z) := by
  have e1 : (A + B) * (P * (Q * V)) - P * (Q * V) * (A + B)
      = P * (A * (Q * V) - Q * V * A) + (B * (P * Q) - P * Q * B) * V := by
    have key : (A + B) * (P * (Q * V)) - P * (Q * V) * (A + B)
        - (P * (A * (Q * V) - Q * V * A) + (B * (P * Q) - P * Q * B) * V)
        = (A * P - P * A) * (Q * V) - P * Q * (V * B - B * V) := by noncomm_ring
    rw [hAP, hBV, sub_self, sub_self, Matrix.zero_mul, Matrix.mul_zero, sub_zero,
      sub_eq_zero] at key
    exact key
  rw [e1, smul_add, ← mul_smul_comm, ← smul_mul_assoc, ih, hS, mul_smul_comm, smul_mul_assoc,
    ← smul_add]
  congr 1
  rw [← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul, ← Matrix.mul_assoc Pᴴ, hP, Matrix.one_mul]
  noncomm_ring

/-- eq:telescoping for the first `k+1` sites of a frame of `L` sites:
`i[Σ_{o<k} h_{o,o+1}, R_k ⋯ R_0] = w (R_k^* R_k ⋯ R_0 - R_k ⋯ R_0 R_0^*)`. -/
theorem tel {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {w : ℝ} (hη : η.h = toCfg h)
    (hS : Complex.I • (emb23 (ι := α) h * (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R)
        - (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R) * emb23 h)
      = (w : ℂ) • (emb12 (κ' := Fin d) G.R - emb13 (κ := Fin d) G.R))
    (b : ℤ) {L : ℕ} : ∀ (k : ℕ) (hk : k + 1 ≤ L),
    Complex.I • (siteHom α (Cfg d L) (∑ o ∈ range k, η.bondF b L (b + o)) * G.Uk (k + 1)
        - G.Uk (k + 1) * siteHom α (Cfg d L) (∑ o ∈ range k, η.bondF b L (b + o)))
      = (w : ℂ) • ((G.Rg ⟨k, hk⟩)ᴴ * G.Uk (k + 1) - G.Uk (k + 1) * (G.Rg ⟨0, by omega⟩)ᴴ)
  | 0, hk => by
    rw [G.Uk_succ (by omega)]
    simp only [Finset.range_zero, Finset.sum_empty, map_zero, Matrix.zero_mul, Matrix.mul_zero,
      sub_self, smul_zero, Uk, Matrix.mul_one]
    obtain ⟨h1, h2⟩ := G.Rg_unitary (⟨0, by omega⟩ : Fin L)
    rw [h1, h2, sub_self, smul_zero]
  | k + 1, hk => by
    have ih := tel hη hS b (L := L) k (by omega)
    rw [G.Uk_succ (k := k + 1) (by omega), G.Uk_succ (k := k) (by omega)] at *
    rw [Finset.sum_range_succ, map_add]
    refine tel_step ?_ ?_ (G.Rg_unitary _).1 (G.Rg_unitary _).1 ih
      (G.suth_frame η hη hS b (o := k) (by omega))
    · -- the bonds `o < k` commute with `R_{k+1}`
      have hc : (siteMU (⟨k + 1, by omega⟩ : Fin L)).Comm
          (∑ o ∈ range k, η.bondF b L (b + o)) :=
        (siteMU _).comm_sum _ (fun o ho => by
          have := Finset.mem_range.1 ho
          exact η.comm_bondF b (b + o) _ (by simp only [Fin.val_mk]; omega)
            (by simp only [Fin.val_mk]; omega))
      exact (G.commute_siteHom_Rg (fun a c => hc a c)).1.eq
    · -- the bond `(k, k+1)` commutes with `R_{k-1} ⋯ R_0`
      exact (G.commute_Uk k (fun i hi => G.comm_bond_Rg η b k i (by omega) (by omega))).1.eq

/-! ### The interval Hamiltonian and eq:telescoping on a frame -/

lemma Ico_eq_image (b : ℤ) (L : ℕ) :
    Finset.Ico b (b + L) = (Finset.range L).image (fun o : ℕ => b + (o : ℤ)) := by
  ext x
  simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(x - b).toNat, by omega, by omega⟩
  · rintro ⟨o, ho, rfl⟩; omega

/-- `H_Λ = Σ_{o<n} h_{o,o+1}` on a frame of `n+1` sites. -/
lemma HZ_succ (b : ℤ) (n : ℕ) :
    η.HZ b (n + 1) = ∑ o ∈ range n, η.bondF b (n + 1) (b + o) := by
  unfold Bond.HZ
  rw [Ico_eq_image, Finset.sum_image (fun x _ y _ h => by simpa using h), Finset.sum_range_succ,
    bondF_eq_zero η b (by omega), add_zero]

/-- **eq:telescoping** on a frame of `n+1` sites:
`i[H_Λ, U] = w (R_n^* U - U R_0^*)` with `U = R_n ⋯ R_0`. -/
theorem tel_full {h : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} {w : ℝ} (hη : η.h = toCfg h)
    (hS : Complex.I • (emb23 (ι := α) h * (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R)
        - (emb13 (κ := Fin d) G.R * emb12 (κ' := Fin d) G.R) * emb23 h)
      = (w : ℂ) • (emb12 (κ' := Fin d) G.R - emb13 (κ := Fin d) G.R))
    (b : ℤ) (n : ℕ) :
    Complex.I • (siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1)) * G.Ug
        - G.Ug * siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1)))
      = (w : ℂ) • ((G.Rg (Fin.last n))ᴴ * G.Ug - G.Ug * (G.Rg ⟨0, n.succ_pos⟩)ᴴ) := by
  rw [HZ_succ, ← G.Uk_eq_Ug]
  exact G.tel η hη hS b n le_rfl

/-! ### Site traces of the gates -/

lemma ptr_thA (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    (SU α j).ptr (thA j X) = auxHom α (Cfg d r) (ptrS X) := by
  rw [ptr_congr (U' := (SU1 α d).map (thA j)) (fun a b => by
      rw [MU.map_E, SU1_E, thA_site, SU_E]; rfl),
    MU.ptr_map, SU1, siteU_ptr, thA_aux]

lemma Rg_add_star {s0 : ℂ} (hsum : G.R + G.Rᴴ = s0 • 1) (j : Fin r) :
    G.Rg j + (G.Rg j)ᴴ = s0 • 1 := by
  unfold Rg; rw [← thA_conjTranspose, ← map_add, hsum, map_smul, map_one]

lemma ptr_Rg {a : ℂ} (hptr : ptrS G.R = a • 1) (j : Fin r) : (SU α j).ptr (G.Rg j) = a • 1 := by
  unfold Rg; rw [ptr_thA, hptr, map_smul, map_one]

lemma SU_comm_Rg {i j : Fin r} (hij : i ≠ j) :
    (SU α i).Comm (G.Rg j) ∧ (SU α i).Comm (G.Rg j)ᴴ := by
  have h := fun a b => G.commute_siteHom_Rg (j := j) (Y := loc i (eu a b))
    (fun a' b' => loc_comm hij _ _)
  exact ⟨SU_comm_of fun a b => (h a b).1, SU_comm_of fun a b => (h a b).2⟩

lemma SU_comm_siteHom {j : Fin r} {X : Matrix (Cfg d r) (Cfg d r) ℂ} (hX : (siteMU j).Comm X) :
    (SU α j).Comm (siteHom α (Cfg d r) X) := by
  intro a b
  rw [SU_E, ← map_mul, ← map_mul]
  exact congrArg _ (hX a b)

/-- `R_k ⋯ R_0 = V R_0` with `V` acting trivially on site `0`. -/
lemma Uk_split {r : ℕ} (h0 : 0 < r) : ∀ k, 1 ≤ k → ∃ V : Matrix (α × Cfg d r) (α × Cfg d r) ℂ,
    G.Uk k = V * G.Rg ⟨0, h0⟩ ∧ (SU α ⟨0, h0⟩).Comm V ∧ (SU α ⟨0, h0⟩).Comm Vᴴ
  | 0, hk => absurd hk (by omega)
  | 1, _ => ⟨1, by rw [G.Uk_succ h0]; simp [Uk], (SU α _).comm_one,
      by rw [conjTranspose_one]; exact (SU α _).comm_one⟩
  | k + 2, _ => by
    obtain ⟨V, hV, c1, c2⟩ := Uk_split h0 (k + 1) (by omega)
    by_cases hk : k + 1 < r
    · have hR := G.SU_comm_Rg (i := ⟨0, h0⟩) (j := ⟨k + 1, hk⟩) (by simp)
      refine ⟨G.Rg ⟨k + 1, hk⟩ * V, ?_, (SU α _).comm_mul hR.1 c1, ?_⟩
      · rw [G.Uk_succ hk, hV, Matrix.mul_assoc]
      · rw [conjTranspose_mul]; exact (SU α _).comm_mul c2 hR.2
    · refine ⟨V, ?_, c1, c2⟩
      show (if h : k + 1 < r then _ else _) = _
      rw [dif_neg hk]; exact hV

/-! ### The finite-volume identity of lem:row-K -/

set_option maxHeartbeats 800000 in
/-- The algebraic core of lem:row-K on `Aux ⊗ (ℂ^d)^{⊗(n+1)}`: with `Ĝ = 1 ⊗ F`,
`Ô = 1 ⊗ O`, `Ĥ = 1 ⊗ H_Λ` and `U = R_n ⋯ R_0`,
`Tr(Ĝ [Ĥ, U^*ÔU]) = Tr(Ĝ U^*[Ĥ, Ô]U)` when `F` acts trivially on site `0` and `O` on the sites
`0` and `n`. -/
theorem core_trace [Nonempty α] (hG : SuthGate G η) (b : ℤ) (n : ℕ)
    {Fm O : Matrix (Cfg d (n + 1)) (Cfg d (n + 1)) ℂ}
    (hF : (siteMU (⟨0, n.succ_pos⟩ : Fin (n + 1))).Comm Fm)
    (hO0 : (siteMU (⟨0, n.succ_pos⟩ : Fin (n + 1))).Comm O)
    (hOn : (siteMU (Fin.last n)).Comm O) :
    trace (siteHom α (Cfg d (n + 1)) Fm
        * (siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1))
            * ((G.Ug)ᴴ * siteHom α (Cfg d (n + 1)) O * G.Ug)
          - (G.Ug)ᴴ * siteHom α (Cfg d (n + 1)) O * G.Ug
            * siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1))))
      = trace (siteHom α (Cfg d (n + 1)) Fm
        * ((G.Ug)ᴴ
          * (siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1)) * siteHom α (Cfg d (n + 1)) O
            - siteHom α (Cfg d (n + 1)) O * siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1)))
          * G.Ug)) := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  obtain ⟨h, w, hη, hS⟩ := hG.sutherland
  obtain ⟨s0, hsum⟩ := hG.real_part
  obtain ⟨a, hptr⟩ := hG.site_trace
  have htel := G.tel_full η hη hS b n
  have hRn := G.Rg_add_star hsum (Fin.last n)
  have hR0s := G.Rg_add_star hsum (⟨0, n.succ_pos⟩ : Fin (n + 1))
  have hR0u := (G.Rg_unitary (⟨0, n.succ_pos⟩ : Fin (n + 1))).2
  have hp0 := G.ptr_Rg hptr (⟨0, n.succ_pos⟩ : Fin (n + 1))
  have hRnO : Commute (siteHom α (Cfg d (n + 1)) O) (G.Rg (Fin.last n)) :=
    (G.commute_siteHom_Rg (fun a b => hOn a b)).1
  have hGR : Commute (siteHom α (Cfg d (n + 1)) Fm) (G.Rg ⟨0, n.succ_pos⟩) :=
    (G.commute_siteHom_Rg (fun a b => hF a b)).1
  obtain ⟨V, hsplit, hV, hVs⟩ := G.Uk_split n.succ_pos (n + 1) (by omega)
  rw [G.Uk_eq_Ug] at hsplit
  have hcG := SU_comm_siteHom (α := α) hF
  have hcO := SU_comm_siteHom (α := α) hO0
  set P0 := SU α (⟨0, n.succ_pos⟩ : Fin (n + 1))
  set U := G.Ug (r := n + 1)
  set H := siteHom α (Cfg d (n + 1)) (η.HZ b (n + 1)) with hHdef
  set Oh := siteHom α (Cfg d (n + 1)) O with hOdef
  set Gm := siteHom α (Cfg d (n + 1)) Fm with hGdef
  set R0 := G.Rg (⟨0, n.succ_pos⟩ : Fin (n + 1))
  set Rn := G.Rg (Fin.last n)
  have hH : Hᴴ = H := by rw [hHdef, conjTranspose_siteHom, η.HZ_conjTranspose]
  set Δ := Rnᴴ * U - U * R0ᴴ with hΔ
  have hK : H * U - U * H = (-Complex.I * (w : ℂ)) • Δ := by
    rw [← smul_smul, ← htel, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  have hK' : H * Uᴴ - Uᴴ * H = (-Complex.I * (w : ℂ)) • Δᴴ := by
    have h := congrArg conjTranspose hK
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH, conjTranspose_smul] at h
    have hs : star (-Complex.I * (w : ℂ)) = Complex.I * w := by simp [Complex.conj_ofReal]
    rw [hs] at h
    rw [← neg_sub, h, ← neg_smul, neg_mul]
  have hD : H * (Uᴴ * Oh * U) - Uᴴ * Oh * U * H - Uᴴ * (H * Oh - Oh * H) * U
      = (H * Uᴴ - Uᴴ * H) * Oh * U + Uᴴ * Oh * (H * U - U * H) := by noncomm_ring
  rw [hK, hK'] at hD
  rw [← sub_eq_zero, ← trace_sub, ← Matrix.mul_sub, hD]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, Matrix.mul_smul, trace_smul]
  refine smul_eq_zero_of_right _ ?_
  have hE : Δᴴ * Oh * U + Uᴴ * Oh * Δ
      = Uᴴ * Oh * (Rn + Rnᴴ) * U - R0 * (Uᴴ * Oh * U) - Uᴴ * Oh * U * R0ᴴ := by
    have h1 : Δᴴ * Oh * U + Uᴴ * Oh * Δ
        - (Uᴴ * Oh * (Rn + Rnᴴ) * U - R0 * (Uᴴ * Oh * U) - Uᴴ * Oh * U * R0ᴴ)
        = Uᴴ * (Rn * Oh - Oh * Rn) * U := by
      rw [hΔ, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul]
      simp only [conjTranspose_conjTranspose]
      noncomm_ring
    rw [hRnO.eq, sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_eq_zero] at h1
    exact h1
  rw [hE, hRn]
  set Y' := Vᴴ * Oh * V with hY'
  have hY : Uᴴ * Oh * U = R0ᴴ * Y' * R0 := by
    rw [hsplit, conjTranspose_mul, hY']; simp only [Matrix.mul_assoc]
  have hY1 : R0 * (Uᴴ * Oh * U) = Y' * R0 := by
    rw [hY, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR0u, Matrix.one_mul]
  have hY2 : Uᴴ * Oh * U * R0ᴴ = R0ᴴ * Y' := by
    rw [hY, Matrix.mul_assoc, hR0u, Matrix.mul_one]
  have hmid : Uᴴ * Oh * (s0 • (1 : Matrix (α × Cfg d (n + 1)) (α × Cfg d (n + 1)) ℂ)) * U
      = s0 • (R0ᴴ * Y' * R0) := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_mul_assoc, hY]
  rw [hY1, hY2, hmid]
  have hcY' : P0.Comm Y' := P0.comm_mul (P0.comm_mul hVs hcO) hV
  have hcGY : P0.Comm (Gm * Y') := P0.comm_mul hcG hcY'
  have hp0s : P0.ptr R0ᴴ = (s0 - a) • 1 := by
    have : R0ᴴ = s0 • 1 - R0 := by rw [← hR0s]; abel
    rw [this, P0.ptr_sub, P0.ptr_smul, P0.ptr_of_comm P0.comm_one, hp0, sub_smul]
  have T1 : trace (Gm * (Y' * R0)) = a * trace (Gm * Y') := by
    rw [← Matrix.mul_assoc, ← P0.trace_ptr, P0.ptr_mul_left hcGY, hp0, Matrix.mul_smul,
      Matrix.mul_one, trace_smul, smul_eq_mul]
  have T2 : trace (Gm * (R0ᴴ * Y')) = (s0 - a) * trace (Gm * Y') := by
    rw [← Matrix.mul_assoc, ← P0.trace_ptr, P0.ptr_mul_right hcY', P0.ptr_mul_left hcG, hp0s,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have T3 : trace (Gm * (R0ᴴ * Y' * R0)) = trace (Gm * Y') := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← hGR.eq, Matrix.mul_assoc Gm R0, hR0u, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_smul, trace_smul,
    smul_eq_mul, T1, T2, T3]
  ring

lemma TcU_zero' : G.TcU (0 : Matrix (Cfg d r) (Cfg d r) ℂ) = 0 := by
  simpa using G.TcU_smul 0 (0 : Matrix (Cfg d r) (Cfg d r) ℂ)

/-- **lem:row-K in finite volume** (proof of lem:row-K): if `F` and `O` act trivially on the boundary
sites of the frame, `Tr([H_Λ, F]^* 𝒯 O) = Tr(F^* 𝒯 [H_Λ, O])`. -/
theorem pair_TcU [Nonempty α] (hG : SuthGate G η) (b : ℤ) {L : ℕ}
    {Fm O : Matrix (Cfg d L) (Cfg d L) ℂ}
    (hF : ∀ j : Fin L, (j.val = 0 ∨ j.val + 1 = L) → (siteMU j).Comm Fm)
    (hO : ∀ j : Fin L, (j.val = 0 ∨ j.val + 1 = L) → (siteMU j).Comm O) :
    trace ((η.HZ b L * Fm - Fm * η.HZ b L)ᴴ * G.TcU O)
      = trace (Fmᴴ * G.TcU (η.HZ b L * O - O * η.HZ b L)) := by
  cases L with
  | zero =>
    have h0 : η.HZ b 0 = 0 := by unfold Bond.HZ; simp
    rw [h0]
    simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, conjTranspose_zero, trace_zero,
      G.TcU_zero']
  | succ n =>
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, η.HZ_conjTranspose]
    have e1 : trace ((Fmᴴ * η.HZ b (n + 1) - η.HZ b (n + 1) * Fmᴴ) * G.TcU O)
        = trace (Fmᴴ * (η.HZ b (n + 1) * G.TcU O - G.TcU O * η.HZ b (n + 1))) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_sub, Matrix.mul_assoc,
        Matrix.mul_assoc, trace_mul_comm (η.HZ b (n + 1)) (Fmᴴ * G.TcU O), Matrix.mul_assoc]
    rw [e1]
    unfold TcU
    rw [← Kpz.Rows.Finite.ptrA_siteHom_mul, ← Kpz.Rows.Finite.ptrA_mul_siteHom, ← Kpz.Rows.Finite.ptrA_sub',
      Kpz.Rows.Finite.trace_mul_ptrA, Kpz.Rows.Finite.trace_mul_ptrA, map_sub, map_mul, map_mul]
    congr 1
    have hF0 : (siteMU (⟨0, n.succ_pos⟩ : Fin (n + 1))).Comm Fmᴴ :=
      Kpz.Rows.Finite.comm_conjTranspose_of (siteMU_star _) (hF _ (Or.inl rfl))
    have h := G.core_trace η hG b n hF0 (hO _ (Or.inl rfl)) (hO (Fin.last n) (Or.inr rfl))
    simpa only [Matrix.mul_assoc] using h

/-! ### lem:row-K for the infinite row -/

/-- **lem:row-K**, pairing form: `⟨KF, TO⟩ = ⟨F, TKO⟩` for local `F`, `O`. -/
theorem inner_K_Trow [Nonempty α] (hG : SuthGate G η) {F O : Hs d} (hF : F ∈ Loc d)
    (hO : O ∈ Loc d) : ⟪η.Kfun F, G.Trow O⟫_ℂ = ⟪F, G.Trow (η.Kfun O)⟫_ℂ := by
  obtain ⟨N, hN⟩ := hF
  obtain ⟨N', hN'⟩ := hO
  set M := max N N' with hM
  have h1 : F ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
    HL_mono (Iv_subset (by have := le_max_left N N'; omega)
      (by have := le_max_left N N'; push_cast; omega)) hN
  have h2 : O ∈ HL (Iv (-(M : ℤ)) (2 * M + 1)) :=
    HL_mono (Iv_subset (by have := le_max_right N N'; omega)
      (by have := le_max_right N N'; push_cast; omega)) hN'
  set b : ℤ := -(M : ℤ) - 1 with hb
  set L : ℕ := 2 * M + 1 + 2 with hL
  have hsub : Iv (-(M : ℤ)) (2 * M + 1) ⊆ Iv b L := Iv_subset (by omega) (by push_cast; omega)
  have eF : emb b L (toMat b L F) = F := emb_eq_of_mem (HL_mono hsub h1)
  have eO : emb b L (toMat b L O) = O := emb_eq_of_mem (HL_mono hsub h2)
  have cF : ∀ j : Fin L, (j.val = 0 ∨ j.val + 1 = L) → (siteMU j).Comm (toMat b L F) := by
    intro j hj
    refine Kpz.Setting.comm_toMat h1 b j ?_
    simp only [Iv, Set.mem_setOf_eq]; rcases hj with h | h <;> (push_cast; omega)
  have cO : ∀ j : Fin L, (j.val = 0 ∨ j.val + 1 = L) → (siteMU j).Comm (toMat b L O) := by
    intro j hj
    refine Kpz.Setting.comm_toMat h2 b j ?_
    simp only [Iv, Set.mem_setOf_eq]; rcases hj with h | h <;> (push_cast; omega)
  rw [η.Kfun_eq h1 (b := b) (L := L) (by omega) (by push_cast; omega),
    η.Kfun_eq h2 (b := b) (L := L) (by omega) (by push_cast; omega), η.KΛ_eq_emb, η.KΛ_eq_emb]
  conv_lhs => rw [← eO]
  conv_rhs => rw [← eF]
  rw [G.inner_Trow_emb, G.inner_Trow_emb, G.pair_TcU η hG b cF cO]

/-- lem:row-K for the adjoint row. -/
theorem inner_K_TrowA [Nonempty α] (hG : SuthGate G η) {F O : Hs d} (hF : F ∈ Loc d)
    (hO : O ∈ Loc d) : ⟪η.Kfun F, G.TrowA O⟫_ℂ = ⟪F, G.TrowA (η.Kfun O)⟫_ℂ := by
  rw [G.inner_TrowA, G.inner_TrowA, ← inner_conj_symm, ← G.inner_K_Trow η hG hO hF,
    inner_conj_symm]

/-- **lem:row-K**: the row commutes with the dynamics, `T U_t = U_t T`. -/
theorem Trow_U [Nonempty α] (hG : SuthGate G η) (t : ℝ) (v : Hs d) :
    G.Trow (η.U t v) = η.U t (G.Trow v) :=
  η.U_comm_of G.Trow (fun _ _ hF hO => G.inner_K_Trow η hG hF hO) t v

/-- lem:row-K for the adjoint row: `T^* U_t = U_t T^*`. -/
theorem TrowA_U [Nonempty α] (hG : SuthGate G η) (t : ℝ) (v : Hs d) :
    G.TrowA (η.U t v) = η.U t (G.TrowA v) :=
  η.U_comm_of G.TrowA (fun _ _ hF hO => G.inner_K_TrowA η hG hF hO) t v

/-- The fibre row commutes with the fibre dynamics: `T(k) U_t(k) = U_t(k) T(k)`. -/
theorem Tf_Uf [Nonempty α] (hG : SuthGate G η) (k t : ℝ) :
    G.Tf k * η.Uf t k = η.Uf t k * G.Tf k :=
  fibOp_comm (η.fibred_U t k) (by rw [η.adjoint_U]; exact η.fibred_U (-t) k)
    (ContinuousLinearMap.ext fun v => G.Trow_U η hG t v)

/-- The fibre row commutes with the spectral projections of the fibre dynamics (fields
`TP_comm`, `TuP_comm` of `LFibre`). -/
theorem Tf_Pk [Nonempty α] (hG : SuthGate G η) (k : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    G.Tf k * η.Pk k B = η.Pk k B * G.Tf k :=
  η.Pk_comm k (fun t => G.Tf_Uf η hG k t) hB

end Gate

/-! ### The gates of a Lax family -/

section Lax

variable {N n : ℕ} {S : Setting N n} {ι : ℕ → Type} [∀ s, Fintype (ι s)]
  [∀ s, DecidableEq (ι s)]

lemma laxR_eq (F : LaxData S ι) (s : ℕ) (u : ℝ) :
    F.R s u = Rof (F.aux s) F.κX (F.c s) (F.W s) u := rfl

lemma lax_W_pos (F : LaxData S ι) (hF1 : F.R1) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    0 < u ^ 2 + F.W s := by
  have := (hF1 s hs).1; positivity

/-- The gate `R_s(u)` of a Lax family on `Aux_s ⊗ V`, unitary by (R1) (def:lax-family). -/
def laxGate (F : LaxData S ι) (hF1 : F.R1) (s : ℕ) (hs : 1 ≤ s) (u : ℝ) : Gate (ι s) n where
  R := F.R s u
  unit_left := (Rof_unitary (F.aux s) F.κX (F.c s) (F.W s) u (lax_W_pos F hF1 hs u)
    (hF1 s hs).2).1
  unit_right := (Rof_unitary (F.aux s) F.κX (F.c s) (F.W s) u (lax_W_pos F hF1 hs u)
    (hF1 s hs).2).2

lemma laxGate_R (F : LaxData S ι) (hF1 : F.R1) (s : ℕ) (hs : 1 ≤ s) (u : ℝ) :
    (laxGate F hF1 s hs u).R = F.R s u := rfl

lemma emb12_smul' {β κ κ' : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (z : ℂ) (X : Matrix (β × κ) (β × κ) ℂ) :
    (emb12 (κ' := κ') (z • X)) = z • emb12 X := by
  ext p p'; simp only [emb12, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma emb13_smul' {β κ κ' : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]
    [Fintype κ'] [DecidableEq κ'] (z : ℂ) (X : Matrix (β × κ') (β × κ') ℂ) :
    (emb13 (κ := κ) (z • X)) = z • emb13 X := by
  ext p p'; simp only [emb13, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- An auxiliary space of a Lax family is nonzero (from the coherent vectors of (R4)). -/
lemma nonempty_aux (F : LaxData S ι) (hF4 : F.R4) {s : ℕ} (hs : 1 ≤ s) : Nonempty (ι s) := by
  obtain ⟨θ, C, ξ, ω, h, -⟩ := hF4
  have h1 := (h s hs).1
  by_contra hne
  rw [not_nonempty_iff] at hne
  unfold nsq at h1
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  norm_num at h1

/-- **The gate `R_s(u)` of a Lax family has the properties used in lem:row-K**, with the bond
of the setting: (R2) divided by `u² + W_s`, `R + R^* = 2u/√(u² + W_s)` and
`τ_site(R) = (u + ic_s)/√(u² + W_s)` (from (R1), `Z_s` Hermitian and `τ_site(Z_s) = c_s`). -/
theorem suthGate_lax [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ} (hs : 1 ≤ s)
    (u : ℝ) : SuthGate (laxGate F hF1 s hs u) (bondOf S) where
  sutherland := by
    refine ⟨S.h, (Real.sqrt (u ^ 2 + F.W s))⁻¹, rfl, ?_⟩
    have h2 := hF2 s hs u
    rw [laxGate_R]
    unfold LaxData.R
    set c : ℂ := ((Real.sqrt (u ^ 2 + F.W s) : ℝ) : ℂ)⁻¹ with hc
    have e1 : emb13 (κ := Fin n) (c • F.L s u) * emb12 (κ' := Fin n) (c • F.L s u)
        = (c * c) • (emb13 (κ := Fin n) (F.L s u) * emb12 (κ' := Fin n) (F.L s u)) := by
      rw [emb12_smul', emb13_smul', smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [e1, emb12_smul', emb13_smul', mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm, h2,
      ← smul_sub, smul_smul]
    congr 1
    rw [hc]; push_cast; ring
  real_part := by
    refine ⟨2 * (u : ℂ) * ((Real.sqrt (u ^ 2 + F.W s) : ℝ) : ℂ)⁻¹, ?_⟩
    rw [laxGate_R, laxR_eq, Rof_conjTranspose]
    unfold Rof
    module
  site_trace := by
    have := S.nonempty
    refine ⟨((Real.sqrt (u ^ 2 + F.W s) : ℝ) : ℂ)⁻¹ * ((u : ℂ) + Complex.I * F.c s), ?_⟩
    have e : ptrS (laxGate F hF1 s hs u).R = trR (laxGate F hF1 s hs u).R := by
      ext i i'; rfl
    rw [e, laxGate_R, laxR_eq]
    unfold Rof
    rw [trR_smul, trR_add, trR_smul, trR_smul, trR_one, trR_Zof]
    module

/-- **lem:row-K for a Lax family**: the fibre rows `T_{s,u}(k)` commute with the fibre dynamics,
for every `s ≥ 1`, every rapidity `u` and every `k` (from (R1), (R2); `Aux_s ≠ 0` by
`nonempty_aux`). -/
theorem lax_Tf_Uf [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ}
    [Nonempty (ι s)] (hs : 1 ≤ s) (u k t : ℝ) :
    (laxGate F hF1 s hs u).Tf k * (bondOf S).Uf t k
      = (bondOf S).Uf t k * (laxGate F hF1 s hs u).Tf k := (laxGate F hF1 s hs u).Tf_Uf (bondOf S) (suthGate_lax F hF1 hF2 hs u) k t

/-- **Fields `TP_comm`, `TuP_comm`** for a Lax family: the fibre rows commute with the spectral
projections of the fibre dynamics. -/
theorem lax_Tf_Pk [NeZero n] (F : LaxData S ι) (hF1 : F.R1) (hF2 : F.R2) {s : ℕ}
    [Nonempty (ι s)] (hs : 1 ≤ s) (u k : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    (laxGate F hF1 s hs u).Tf k * (bondOf S).Pk k B
      = (bondOf S).Pk k B * (laxGate F hF1 s hs u).Tf k := (laxGate F hF1 s hs u).Tf_Pk (bondOf S) (suthGate_lax F hF1 hF2 hs u) k hB

end Lax

end Kpz.Rows
