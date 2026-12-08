import Kpz.CurrentBound.LocalCurrent
import Kpz.Rows.SymGate

/-!
# One- and two-site identities for lem:charge-row

* `chn_QA`: `k` trivial sites multiply `Q_A` by `λ^k` (lem:onesite(ii)).
* One-site model (`L1`, `U1`, `R1` of `Kpz/Rows/SymGate.lean`): `Phi1_QA` (lem:onesite(ii)),
  `Phi1_one_q` (the identity `R^*q R = q + Q_A - R^*Q_A R` of the proof of lem:charge-row (i),
  from lem:lax-algebra(iii)), `tauA_Phi1_QA_q` (lem:onesite(iii)), `tauA_QA_sq`
  (lem:onesite(iv): `‖Q_A‖² = γ_s χ`).
* `g_abstract`: the two-site computation of `g` in the proof of lem:charge-row (iii), in any
  algebra with commuting site units `U`, `V` (lem:onesite(v), lem:lax-algebra(iii)).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix Finset Complex Kpz.Lax
open scoped Kronecker ComplexConjugate

namespace Kpz.Rows

open Kpz.CurrentBound

/-! ### The two-site computation -/

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d s : ℕ} [NeZero d]
  {L : GlRel (Matrix ι ι ℂ) d s} {U V : MU (Matrix ι ι ℂ) (Fin d)}

lemma comm_Z_other (hUV : U.Commutes V) (hc : CommU L U) : U.Comm (Zop L V) := by
  unfold Zop
  exact U.comm_sub (comm_X_other hUV hc) (U.comm_smul _ U.comm_one)

lemma comm_R_other (hUV : U.Commutes V) (hc : CommU L U) (u : ℝ) : U.Comm (Rop L V u) := by
  unfold Rop
  exact U.comm_smul _ (U.comm_add (U.comm_smul _ U.comm_one) (U.comm_smul _ (comm_Z_other hUV hc)))

lemma comm_siteOp_other (hUV : U.Commutes V) (q : Matrix (Fin d) (Fin d) ℂ) :
    U.Comm (siteOp V q) := by
  unfold siteOp MU.blk
  exact U.comm_sum _ fun x _ => U.comm_sum _ fun y _ =>
    U.comm_mul (U.comm_smul _ U.comm_one) (fun a b => (hUV a b x y).symm)

lemma trace_mul_ptr_right {Y : Matrix ι ι ℂ} (hY : U.Comm Y) (X : Matrix ι ι ℂ) :
    trace (X * Y) = trace (U.ptr X * Y) := by
  rw [← U.trace_ptr (X * Y), U.ptr_mul_right hY]

lemma swap_siteOp (q : Matrix (Fin d) (Fin d) ℂ) :
    swap U V * siteOp V q = siteOp U q * swap U V := by
  unfold siteOp MU.blk
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [smul_mul_assoc, one_mul, mul_smul_comm, swap_E2, smul_mul_assoc, smul_mul_assoc, one_mul]

lemma commute_siteOp_gE (hUV : U.Commutes V) (hc2 : CommU L V) (q : Matrix (Fin d) (Fin d) ℂ) :
    (∀ a b, Commute (siteOp V q) (L.g a b)) ∧ (∀ a b, Commute (siteOp V q) (U.E a b)) := by
  constructor
  · intro a b
    unfold siteOp MU.blk
    refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
    exact Commute.mul_left ((Commute.one_left _).smul_left _) (hc2 a b x y).symm
  · intro a b
    unfold siteOp MU.blk
    refine Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_
    exact Commute.mul_left ((Commute.one_left _).smul_left _) (hUV a b x y).symm

lemma commute_siteOp_R (hUV : U.Commutes V) (hc2 : CommU L V) (q : Matrix (Fin d) (Fin d) ℂ)
    (u : ℝ) : Commute (siteOp V q) (Rop L U u) :=
  commute_Rop (commute_siteOp_gE hUV hc2 q).1 (commute_siteOp_gE hUV hc2 q).2 u

lemma commute_siteOp_starR (hg : StarG L) (hU : StarU U) (hc1 : CommU L U) (hUV : U.Commutes V)
    (hc2 : CommU L V) (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :
    Commute (siteOp V q) (star (Rop L U u)) := by
  have hZ := commute_Zop (commute_siteOp_gE hUV hc2 q).1 (commute_siteOp_gE hUV hc2 q).2
  rw [star_R hg hU hc1 u]
  exact (((Commute.one_right _).smul_right _).add_right (hZ.smul_right _)).smul_right _

/-- `[X_V, q_V] = Q Z_V - Z_V Q` (lem:lax-algebra(iii): `Z` commutes with `Q + q`). -/
lemma comm_Xq (hc : CommU L V) (q : Matrix (Fin d) (Fin d) ℂ) :
    Xop L V * siteOp V q - siteOp V q * Xop L V = L.Q q * Zop L V - Zop L V * L.Q q := by
  have h := Z_comm_Q_add_site hc q
  rw [mul_add, add_mul] at h
  have h' := sub_eq_zero.2 h
  have e : Xop L V * siteOp V q - siteOp V q * Xop L V
      = Zop L V * siteOp V q - siteOp V q * Zop L V := by
    unfold Zop; rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  rw [e, ← sub_eq_zero, ← h']; abel

/-- **The constant `g` of lem:charge-row (iii)** (two-site form):
`τ(j (R_V R_U)^* Q (R_V R_U)) = (2u/W²) τ(Q²)` with `j = i(q_U - q_V)P_{UV}`. -/
theorem g_abstract (hg : StarG L) (hU : StarU U) (hV : StarU V) (hUV : U.Commutes V)
    (hc1 : CommU L U) (hc2 : CommU L V) (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ)
    (hq : trace q = 0) :
    trace ((Complex.I • ((siteOp U q - siteOp V q) * swap U V))
      * (star (Rop L U u) * star (Rop L V u) * L.Q q * (Rop L V u * Rop L U u)))
      = ((2 * u / Kpz.Wu s u ^ 2 : ℝ) : ℂ) * trace (L.Q q * L.Q q) := by
  set RU := Rop L U u with hRU
  set RV := Rop L V u with hRV
  set Q := L.Q q with hQ
  set Z := Zop L V with hZ
  set P := swap U V with hP
  set qU := siteOp U q with hqU
  set qV := siteOp V q with hqV
  set W : ℂ := ((Kpz.Wu s u : ℝ) : ℂ) with hWdef
  set W0c : ℂ := ((W0 s : ℝ) : ℂ) with hW0
  have hW : W ≠ 0 := by rw [hWdef]; exact_mod_cast (Wu_pos s u).ne'
  have hJ : (qU - qV) * P = P * qV - qV * P := by
    rw [sub_mul, hP, hqV, swap_siteOp]
  -- step 1: cyclicity
  have h1 : trace ((Complex.I • ((qU - qV) * P)) * (star RU * star RV * Q * (RV * RU)))
      = trace ((RU * (Complex.I • ((qU - qV) * P)) * star RU) * (star RV * Q * RV)) := by
    rw [show (Complex.I • ((qU - qV) * P)) * (star RU * star RV * Q * (RV * RU))
        = ((Complex.I • ((qU - qV) * P)) * star RU * star RV * Q * RV) * RU by
          simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  -- step 2: partial trace over the site of `U`
  have hY : U.Comm (star RV * Q * RV) :=
    U.comm_mul (U.comm_mul (star_comm hU (comm_R_other hUV hc1 u)) (commU_Q hc1 q))
      (comm_R_other hUV hc1 u)
  have hqVc : U.Comm qV := comm_siteOp_other hUV q
  have hcomm : Commute qV RU := commute_siteOp_R hUV hc2 q u
  have hcomm' : Commute qV (star RU) := commute_siteOp_starR hg hU hc1 hUV hc2 q u
  have hconj : RU * (Complex.I • ((qU - qV) * P)) * star RU
      = Complex.I • (RU * P * star RU * qV - qV * (RU * P * star RU)) := by
    rw [hJ, mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    apply congrArg (fun M : Matrix ι ι ℂ => Complex.I • M)
    rw [show RU * (P * qV) * star RU = RU * P * (qV * star RU) by simp only [Matrix.mul_assoc],
      hcomm'.eq, show RU * (qV * P) * star RU = (RU * qV) * P * star RU by
        simp only [Matrix.mul_assoc], ← hcomm.eq]
    simp only [Matrix.mul_assoc]
  have h3 : U.ptr (RU * (Complex.I • ((qU - qV) * P)) * star RU)
      = (Complex.I * W⁻¹) • (Q * Z - Z * Q) := by
    rw [hconj, U.ptr_smul, U.ptr_sub, U.ptr_mul_right hqVc, U.ptr_mul_left hqVc,
      onesite_v hg hUV hU hc1 hc2 u, ← comm_Xq hc2 q, ← hqV, ← hWdef]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_mul_assoc,
      mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_add, smul_smul]
    abel
  -- step 3: conjugation of `Q` by the gate of `V`
  have h4 : star RV * Q * RV = W⁻¹ • (((u : ℂ) * u) • Q + ((u : ℂ) * Complex.I) • (Q * Z - Z * Q)
      + Z * Q * Z) := conj_R hg hV hc2 u Q
  -- step 4: traces
  have hZZ : Z * Z = W0c • (1 : Matrix ι ι ℂ) := Z_mul_Z hc2
  have hNQ : trace ((Q * Z - Z * Q) * Q) = 0 := by
    rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc, Matrix.trace_mul_comm Q (Z * Q),
      Matrix.mul_assoc, sub_self]
  have hNZQZ : trace ((Q * Z - Z * Q) * (Z * Q * Z)) = 0 := by
    have e1 : (Q * Z) * (Z * Q * Z) = W0c • (Q * Q * Z) := by
      rw [show (Q * Z) * (Z * Q * Z) = Q * (Z * Z) * Q * Z by simp only [Matrix.mul_assoc], hZZ,
        mul_smul_comm, Matrix.mul_one, smul_mul_assoc, smul_mul_assoc]
    have e2 : trace ((Z * Q) * (Z * Q * Z)) = W0c * trace (Q * Z * Q) := by
      rw [show (Z * Q) * (Z * Q * Z) = (Z * Q * Z * Q) * Z by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Z * (Z * Q * Z * Q) = (Z * Z) * (Q * Z * Q) by
          simp only [Matrix.mul_assoc], hZZ, smul_mul_assoc, Matrix.one_mul, trace_smul,
        smul_eq_mul]
    rw [Matrix.sub_mul, trace_sub, e1, e2, trace_smul, smul_eq_mul, Matrix.trace_mul_cycle Q Z Q,
      sub_self]
  have hQZQZ : trace (Q * Z * Q * Z) = (W0c - 1) * trace (Q * Q) := by
    have hQV : V.Comm Q := commU_Q hc2 q
    rw [show Q * Z * Q * Z = Q * (Z * Q * Z) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, trace_mul_ptr_right hQV, ptr_ZMZ' hc2 hQV, L.cas_Q q hq, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne d)), one_smul, ← hQ, ← hW0,
      show W0c • Q - Q = (W0c - 1) • Q by rw [sub_smul, one_smul], smul_mul_assoc, trace_smul,
      smul_eq_mul]
  have hNN : trace ((Q * Z - Z * Q) * (Q * Z - Z * Q)) = -2 * trace (Q * Q) := by
    have e1 : trace (Q * Z * (Z * Q)) = W0c * trace (Q * Q) := by
      rw [show Q * Z * (Z * Q) = Q * (Z * Z) * Q by simp only [Matrix.mul_assoc], hZZ,
        mul_smul_comm, Matrix.mul_one, smul_mul_assoc, trace_smul, smul_eq_mul]
    have e2 : trace (Z * Q * (Z * Q)) = trace (Q * Z * Q * Z) := by
      rw [show Z * Q * (Z * Q) = Z * (Q * Z * Q) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
    have e3 : trace (Z * Q * (Q * Z)) = W0c * trace (Q * Q) := by
      rw [show Z * Q * (Q * Z) = Z * ((Q * Q) * Z) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Q * Q * Z * Z = (Q * Q) * (Z * Z) by
          simp only [Matrix.mul_assoc], hZZ, mul_smul_comm, Matrix.mul_one, trace_smul, smul_eq_mul]
    have e4 : trace (Q * Z * (Q * Z)) = trace (Q * Z * Q * Z) := by
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub, e1, e2,
      e3, e4, hQZQZ]
    ring
  rw [h1, trace_mul_ptr_right hY, h3, h4, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul,
    Matrix.mul_add, Matrix.mul_add, mul_smul_comm, mul_smul_comm, trace_add, trace_add,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (Q * Z - Z * Q) * Q = (Q * Z - Z * Q) * Q from rfl, hNQ, hNZQZ, hNN]
  have hWu : (((2 * u / Kpz.Wu s u ^ 2 : ℝ)) : ℂ) = 2 * u * (W⁻¹ * W⁻¹) := by
    rw [hWdef]; push_cast; ring
  rw [hWu]
  ring_nf
  rw [Complex.I_sq]
  ring

end Abstract

/-! ### Partial trace over the site -/

section PtrS2

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma ptrS_add (X Y : Matrix (α × β) (α × β) ℂ) : ptrS (X + Y) = ptrS X + ptrS Y := by
  ext i i'; simp only [ptrS, Matrix.add_apply, Finset.sum_add_distrib, mul_add]

lemma ptrS_sub (X Y : Matrix (α × β) (α × β) ℂ) : ptrS (X - Y) = ptrS X - ptrS Y := by
  ext i i'; simp only [ptrS, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]

lemma ptrS_smul (c : ℂ) (X : Matrix (α × β) (α × β) ℂ) : ptrS (c • X) = c • ptrS X := by
  ext i i'; simp only [ptrS, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

lemma ptrS_auxHom [Nonempty β] (M : Matrix α α ℂ) : ptrS (auxHom α β M) = M := by
  ext i i'
  simp only [ptrS, auxHom_apply, kronecker_apply, Matrix.one_apply, if_true, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul]

lemma ptrS_site_aux (Y : Matrix β β ℂ) (M : Matrix α α ℂ) :
    ptrS (siteHom α β Y * auxHom α β M) = ((Fintype.card β : ℂ)⁻¹ * trace Y) • M := by
  rw [siteHom_apply, auxHom_apply, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  ext i i'
  simp only [ptrS, kronecker_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply, ← Finset.mul_sum,
    Finset.sum_mul]
  ring

end PtrS2

/-! ### Chain utilities -/

variable {d s : ℕ} [NeZero d]

/-! ### The one-site model -/

variable (s) in
/-- `Q_A = Q_A(q) = Σ_ab q_ab G_ab ∈ End(Aux_s)` (sec:lax). -/
def QA (q : Matrix (Fin d) (Fin d) ℂ) : Matrix (SymIdx d s) (SymIdx d s) ℂ := (symRep d s).Q q

lemma L1_Q (q : Matrix (Fin d) (Fin d) ℂ) :
    (L1 (d := d) (s := s)).Q q = auxHom (SymIdx d s) (Fin d) (QA s q) := by
  unfold QA GlRel.Q
  simp only [map_sum, map_smul, L1_g]; rfl

lemma siteOp_U1 (Y : Matrix (Fin d) (Fin d) ℂ) :
    siteOp (U1 (d := d) (s := s)) Y = siteHom (SymIdx d s) (Fin d) Y := by
  unfold siteOp MU.blk
  conv_rhs => rw [matrix_eq_sum_eu Y]
  simp only [map_sum, map_smul, U1_E, smul_mul_assoc, Matrix.one_mul, eu]

lemma U1_ptr (X : Matrix (One1 d s) (One1 d s) ℂ) :
    (U1 (d := d) (s := s)).ptr X = auxHom (SymIdx d s) (Fin d) (ptrS X) := siteU_ptr X

lemma commute_R1_QA_site (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) :
    Commute (R1 s u (d := d)) (auxHom (SymIdx d s) (Fin d) (QA s q) + siteHom (SymIdx d s) (Fin d) q) := by
  have h := Z_comm_Q_add_site (L1_comm (d := d) (s := s)) q
  rw [L1_Q, siteOp_U1] at h
  unfold R1 Rop
  exact (((Commute.one_left _).smul_left _).add_left
    ((show Commute _ _ from h).smul_left _)).smul_left _

/-- lem:onesite(ii) in the chain normalization: `Φ(Q_A; 1, 1) = λ Q_A`. -/
lemma Phi1_QA (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (hq : trace q = 0) :
    (symGate s u).Phi (QA s q) 1 1 = (1 - ((Kpz.Wu s u : ℝ) : ℂ)⁻¹) • QA s q := by
  have h := onesite_ii (L1_star (d := d) (s := s)) U1_star L1_comm u q hq
  rw [L1_Q, U1_ptr, star_eq_conjTranspose, ← map_smul] at h
  have h' := congrArg ptrS h
  rw [ptrS_auxHom, ptrS_auxHom] at h'
  unfold Kpz.Rows.Gate.Phi; rw [symGate_R]; unfold R1
  rw [map_one, Matrix.one_mul, Matrix.mul_one, h']

/-- `R^*(1 ⊗ q)R = 1 ⊗ q + Q_A ⊗ 1 - R^*(Q_A ⊗ 1)R` (proof of lem:charge-row (i)), traced
against an output letter `Y_o`. -/
lemma Phi1_one_q (u : ℝ) (q Yo : Matrix (Fin d) (Fin d) ℂ) :
    (symGate s u).Phi 1 q Yo = ((d : ℂ)⁻¹ * trace (Yo * q)) • 1 + ((d : ℂ)⁻¹ * trace Yo) • QA s q
      - (symGate s u).Phi (QA s q) 1 Yo := by
  have hc := commute_R1_QA_site (d := d) (s := s) u q
  have hR := (R1_unitary (s := s) (d := d) u).1
  have key : (R1 s u)ᴴ * siteHom (SymIdx d s) (Fin d) q * R1 s u
      = auxHom (SymIdx d s) (Fin d) (QA s q) + siteHom (SymIdx d s) (Fin d) q
        - (R1 s u)ᴴ * auxHom (SymIdx d s) (Fin d) (QA s q) * R1 s u := by
    have h1 : (R1 s u)ᴴ * (auxHom (SymIdx d s) (Fin d) (QA s q) + siteHom (SymIdx d s) (Fin d) q)
        * R1 s u = auxHom (SymIdx d s) (Fin d) (QA s q) + siteHom (SymIdx d s) (Fin d) q := by
      rw [Matrix.mul_assoc, ← hc.eq, ← Matrix.mul_assoc, hR, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul] at h1
    rw [← h1]; abel
  have hL : (symGate s u).Phi 1 q Yo
      = ptrS (siteHom (SymIdx d s) (Fin d) Yo * ((R1 s u)ᴴ * siteHom (SymIdx d s) (Fin d) q * R1 s u)) := by
    unfold Kpz.Rows.Gate.Phi; rw [symGate_R, map_one, Matrix.one_mul]
  have hR' : (symGate s u).Phi (QA s q) 1 Yo
      = ptrS (siteHom (SymIdx d s) (Fin d) Yo
        * ((R1 s u)ᴴ * auxHom (SymIdx d s) (Fin d) (QA s q) * R1 s u)) := by
    unfold Kpz.Rows.Gate.Phi; rw [symGate_R, map_one, Matrix.mul_one]
  rw [hL, hR', key, Matrix.mul_sub, Matrix.mul_add, ptrS_sub, ptrS_add, ptrS_site_aux, ← map_mul,
    ptrS_siteHom, Fintype.card_fin]
  abel

/-- lem:onesite(iii): `τ_A Φ(Q_A; 1, q) = W^{-1} τ_A(Q_A²)`. -/
lemma tauA_Phi1_QA_q (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (hq : trace q = 0) :
    Kpz.Rows.Gate.tauA ((symGate s u).Phi (QA s q) 1 q) = ((Kpz.Wu s u : ℝ) : ℂ)⁻¹ * Kpz.Rows.Gate.tauA (QA s q * QA s q) := by
  have h := onesite_iii' (L1_star (d := d) (s := s)) U1_star L1_comm u q hq
  rw [siteOp_U1, L1_Q, star_eq_conjTranspose] at h
  have hc : (U1 (d := d) (s := s)).Comm (auxHom (SymIdx d s) (Fin d) (QA s q)) := by
    rw [← L1_Q]; exact commU_Q L1_comm q
  unfold Kpz.Rows.Gate.tauA Kpz.Rows.Gate.Phi
  rw [symGate_R]; unfold R1
  rw [map_one, Matrix.mul_one, trace_ptrS, Fintype.card_fin]
  set R := Rop (L1 (d := d) (s := s)) U1 u
  rw [show siteHom (SymIdx d s) (Fin d) q * (Rᴴ * auxHom (SymIdx d s) (Fin d) (QA s q) * R)
      = (siteHom (SymIdx d s) (Fin d) q * Rᴴ * auxHom (SymIdx d s) (Fin d) (QA s q)) * R by
        simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show R * (siteHom (SymIdx d s) (Fin d) q * Rᴴ * auxHom (SymIdx d s) (Fin d) (QA s q))
      = (R * siteHom (SymIdx d s) (Fin d) q * Rᴴ) * auxHom (SymIdx d s) (Fin d) (QA s q) by
        simp only [Matrix.mul_assoc],
    trace_mul_ptr_right hc, h, smul_mul_assoc, ← map_mul, trace_smul, trace_auxHom,
    Fintype.card_fin, smul_eq_mul]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  field_simp

/-- lem:onesite(iv): `τ_A(Q_A²) = γ_s χ` for Hermitian traceless `q`. -/
lemma tauA_QA_sq (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq : trace q = 0) :
    Kpz.Rows.Gate.tauA (QA s q * QA s q) = ((gam d s * chi q : ℝ) : ℂ) := by
  have hA : (Fintype.card (SymIdx d s) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let τ : Matrix (SymIdx d s) (SymIdx d s) ℂ →ₗ[ℂ] ℂ :=
    ((Fintype.card (SymIdx d s) : ℂ)⁻¹) • Matrix.traceLinearMap (SymIdx d s) ℂ ℂ
  have hτ : ∀ M, τ M = Kpz.Rows.Gate.tauA M := fun M => by
    simp only [τ, LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul, Kpz.Rows.Gate.tauA]
  have hτ1 : τ 1 = 1 := by rw [hτ, Kpz.Rows.Gate.tauA, trace_one, inv_mul_cancel₀ hA]
  have hτc : ∀ x y, τ (x * y) = τ (y * x) := fun x y => by rw [hτ, hτ, Kpz.Rows.Gate.tauA, Kpz.Rows.Gate.tauA, Matrix.trace_mul_comm]
  have h := tau_QQ (symRep d s) τ hτ1 hτc hd q hq
  rw [hqH, hτ] at h
  unfold QA; rw [h]
  have him : (trace (q * q)).im = 0 := by have := trace_self_im q; rwa [hqH] at this
  have e : trace (q * q) = (((trace (q * q)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [e]
  unfold gam chi
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  push_cast
  field_simp

/-- Trivial sites multiply `Q_A` by `λ = 1 - 1/W` each (proof of lem:charge-row (ii)). -/
lemma chn_QA (u : ℝ) (q : Matrix (Fin d) (Fin d) ℂ) (hq : trace q = 0)
    {Ai Ao : ℤ → Matrix (Fin d) (Fin d) ℂ} (a : ℤ) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → Ai (a + j) = 1) → (∀ j : ℕ, j < k → Ao (a + j) = 1) →
    (symGate s u).chn Ai Ao a k (QA s q) = ((1 - ((Kpz.Wu s u : ℝ) : ℂ)⁻¹) ^ k) • QA s q
  | 0, _, _ => by show QA s q = _; rw [pow_zero, one_smul]
  | k + 1, hi, ho => by
    show (symGate s u).chn Ai Ao a k ((symGate s u).Phi (QA s q) (Ai (a + k)) (Ao (a + k))) = _
    rw [hi k (by omega), ho k (by omega), Phi1_QA u q hq, Kpz.Rows.Gate.chn_smul,
      chn_QA u q hq a k (fun j hj => hi j (by omega)) (fun j hj => ho j (by omega)), smul_smul,
      pow_succ']

/-! ### `g` on the two-site interval -/

lemma jcur_conjTranspose {r : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) {y y' : Fin r}
    (hyy : y ≠ y') : (jcur q y y')ᴴ = jcur q y y' := by
  have hPA : Psw (d := d) y y' * (loc y q - loc y' q) = -((loc y q - loc y' q) * Psw y y') := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← loc_mul_Psw hyy, ← loc'_mul_Psw hyy]; abel
  unfold jcur
  rw [conjTranspose_smul, conjTranspose_mul, Psw_conjTranspose hyy, conjTranspose_sub,
    conjTranspose_loc, conjTranspose_loc, hqH, hPA, smul_neg, ← neg_smul, Complex.star_def,
    Complex.conj_I, neg_neg]

lemma siteOp_Fc {r : ℕ} (j : Fin r) (Y : Matrix (Fin d) (Fin d) ℂ) :
    siteOp ((Fc d s r).U j) Y = siteHom (SymIdx d s) (Cfg d r) (loc j Y) := by
  unfold siteOp MU.blk
  rw [loc_eq_sum]
  simp only [map_sum, map_smul, Fc_U_E, siteMU_E, smul_mul_assoc, Matrix.one_mul]

lemma swap_Fc {r : ℕ} (y y' : Fin r) :
    Lax.swap ((Fc d s r).U y) ((Fc d s r).U y') = siteHom (SymIdx d s) (Cfg d r) (Psw y y') := by
  unfold Psw Lax.swap
  simp only [map_sum, map_mul, Fc_U_E, siteMU_E]

lemma Fc_L_Q {r : ℕ} (q : Matrix (Fin d) (Fin d) ℂ) :
    (Lc d s r).Q q = auxHom (SymIdx d s) (Cfg d r) (QA s q) := by
  unfold QA GlRel.Q
  simp only [map_sum, map_smul, Fc_L_g]; rfl

/-- **`g` of lem:charge-row (iii)** on the interval `{0, 1}`:
`d^{-2} Tr(j^* 𝒯_b(Q_A)) = 2uγ_sχ/W²`, where `𝒯_b(M) = τ_A(U^*(M ⊗ 1)U)`. -/
theorem trace_jcur_Tb (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q)
    (hq : trace q = 0) (u : ℝ) :
    ((d : ℂ) ^ 2)⁻¹ * trace ((jcur q (0 : Fin 2) 1)ᴴ * (symGate s u).Tb (QA s q) 1)
      = ((2 * u * gam d s * chi q / Kpz.Wu s u ^ 2 : ℝ) : ℂ) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hg := g_abstract (Lc_star (d := d) (s := s) (r := 2)) ((Uc_star (d := d) (s := s) (r := 2)) 0) ((Uc_star (d := d) (s := s) (r := 2)) 1) ((Fc d s 2).hUU 0 1 h01)
    ((Lc_Uc (d := d) (s := s) (r := 2)) 0) ((Lc_Uc (d := d) (s := s) (r := 2)) 1) u q hq
  simp only [← Fc_U] at hg
  rw [siteOp_Fc, siteOp_Fc, swap_Fc, ← map_sub, ← map_mul, ← map_smul, Fc_L_Q] at hg
  have hJ : Complex.I • ((loc (0 : Fin 2) q - loc 1 q) * Psw 0 1) = jcur q (0 : Fin 2) 1 := rfl
  rw [hJ, star_eq_conjTranspose, star_eq_conjTranspose] at hg
  unfold Kpz.Rows.Gate.Tb
  rw [map_one, Matrix.mul_one, trace_mul_ptrA, jcur_conjTranspose hqH h01, Kpz.Rows.Gate.Ug_two,
    conjTranspose_mul]
  have e : siteHom (SymIdx d s) (Cfg d 2) (jcur q 0 1)
      * (((symGate s u).Rg 0)ᴴ * ((symGate s u).Rg 1)ᴴ * auxHom (SymIdx d s) (Cfg d 2) (QA s q) * ((symGate s u).Rg 1 * (symGate s u).Rg 0))
      = siteHom (SymIdx d s) (Cfg d 2) (jcur q 0 1)
      * ((Rop (Lc d s 2) ((Fc d s 2).U 0) u)ᴴ * (Rop (Lc d s 2) ((Fc d s 2).U 1) u)ᴴ
        * auxHom (SymIdx d s) (Cfg d 2) (QA s q)
        * (Rop (Lc d s 2) ((Fc d s 2).U 1) u * Rop (Lc d s 2) ((Fc d s 2).U 0) u)) := by
    rw [Rg_eq_Rop, Rg_eq_Rop]
  have hsq := tauA_QA_sq (s := s) hd hqH hq
  unfold Kpz.Rows.Gate.tauA at hsq
  have hA : (Fintype.card (SymIdx d s) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have this : trace (QA s q * QA s q) = (Fintype.card (SymIdx d s) : ℂ) * ((gam d s * chi q : ℝ) : ℂ) := by
    rw [← hsq, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  rw [e, hg, ← map_mul, trace_auxHom, this]
  generalize (Fintype.card (SymIdx d s) : ℂ) = A at hA ⊢
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hW : ((Kpz.Wu s u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Wu_pos s u).ne'
  push_cast
  field_simp

/-- The one-site value in the proof of lem:charge-row (ii):
`d^{-1} Tr(q^* 𝒯_b(Q_A)) = γ_s χ/W` on one site (lem:onesite(iii),(iv)). -/
theorem trace_loc_Tb (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q)
    (hq : trace q = 0) (u : ℝ) :
    ((d : ℂ) ^ 1)⁻¹ * trace ((loc (0 : Fin 1) q)ᴴ * (symGate s u).Tb (QA s q) 1)
      = ((Kpz.Wu s u : ℝ) : ℂ)⁻¹ * ((gam d s * chi q : ℝ) : ℂ) := by
  set F := Fc d s 1
  have h := onesite_iii' (Lc_star (d := d) (s := s) (r := 1)) (Uc_star 0) (Lc_Uc 0) u q hq
  simp only [← Fc_U] at h
  rw [siteOp_Fc, Fc_L_Q, star_eq_conjTranspose] at h
  have hc : (F.U 0).Comm (auxHom (SymIdx d s) (Cfg d 1) (QA s q)) := by
    rw [← Fc_L_Q]; exact commU_Q (Lc_Uc 0) q
  unfold Kpz.Rows.Gate.Tb
  rw [map_one, Matrix.mul_one, trace_mul_ptrA, conjTranspose_loc, hqH, Kpz.Rows.Gate.Ug_one]
  set R := (symGate (d := d) s u).Rg (0 : Fin 1)
  have hR : R = Rop (Lc d s 1) (F.U 0) u := Rg_eq_Rop 0 u
  rw [show siteHom (SymIdx d s) (Cfg d 1) (loc 0 q) * (Rᴴ * auxHom (SymIdx d s) (Cfg d 1) (QA s q) * R)
      = (siteHom (SymIdx d s) (Cfg d 1) (loc 0 q) * Rᴴ * auxHom (SymIdx d s) (Cfg d 1) (QA s q)) * R by
        simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm,
    show R * (siteHom (SymIdx d s) (Cfg d 1) (loc 0 q) * Rᴴ * auxHom (SymIdx d s) (Cfg d 1) (QA s q))
      = (R * siteHom (SymIdx d s) (Cfg d 1) (loc 0 q) * Rᴴ) * auxHom (SymIdx d s) (Cfg d 1) (QA s q) by
        simp only [Matrix.mul_assoc],
    trace_mul_ptr_right hc, hR, h, smul_mul_assoc, ← map_mul, trace_smul, trace_auxHom, smul_eq_mul]
  have hsq := tauA_QA_sq (s := s) hd hqH hq
  unfold Kpz.Rows.Gate.tauA at hsq
  have hA : (Fintype.card (SymIdx d s) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have this : trace (QA s q * QA s q)
      = (Fintype.card (SymIdx d s) : ℂ) * ((gam d s * chi q : ℝ) : ℂ) := by
    rw [← hsq, ← mul_assoc, mul_inv_cancel₀ hA, one_mul]
  rw [this]
  generalize (Fintype.card (SymIdx d s) : ℂ) = A at hA ⊢
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hW : ((Kpz.Wu s u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Wu_pos s u).ne'
  push_cast
  field_simp

lemma QA_conjTranspose (q : Matrix (Fin d) (Fin d) ℂ) : (QA s q)ᴴ = QA s qᴴ := by
  unfold QA GlRel.Q
  rw [conjTranspose_sum]
  simp_rw [conjTranspose_sum, conjTranspose_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [conjTranspose_apply, ← star_eq_conjTranspose]
  exact congrArg (fun M : Matrix (SymIdx d s) (SymIdx d s) ℂ => star (q b a) • M)
    (symRep_star b a)

end Kpz.Rows
