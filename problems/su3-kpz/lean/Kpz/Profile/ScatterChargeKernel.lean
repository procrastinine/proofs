import Kpz.Profile.LimitCollapse
import Kpz.Rows.ChargeLax

/-!
# A two-row kernel from one unshifted cut pairing

Truncating a cut one site earlier multiplies it by the one-site
eigenvalue. The same eigenvalue determines its overlap with a charge
on the last site. Thus the inner product of two transported charges
only needs the cut pairing with no relative translation.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]
  {G : Gate ι d} {H : Gate κ d}
  {Q : Matrix ι ι ℂ} {P : Matrix κ κ ℂ} {q : Matrix (Fin d) (Fin d) ℂ}
  {lam mu : ℂ}

lemma trace_partial (Z : Matrix (ι × κ) (ι × κ) ℂ) : tauA (ptrS Z) = tauA Z := by
  rw [tauA, tauA, trace_ptrS, Fintype.card_prod, Nat.cast_mul, mul_inv, mul_assoc]

lemma partial_aux_mul (A : Matrix ι ι ℂ) (Z : Matrix (ι × κ) (ι × κ) ℂ) :
    ptrS (auxHom ι κ A * Z) = A * ptrS Z := by
  rw [auxHom_apply]
  exact trR_kron_mul A Z

lemma charge_last (h : G.ChargeGate Q q lam) (hq : trace q = 0) :
    tauA (G.Phi Q 1 q) = (1 - lam) * tauA (Q * Q) := by
  let A := auxHom ι (Fin d) Q
  let B := siteHom ι (Fin d) q
  let Z := G.Rᴴ * A * G.R
  have hc : Commute G.R (A+B) := h.comm
  have he : tauA ((A+B) * Z) = tauA ((A+B) * A) := by
    rw [show (A+B) * Z = G.Rᴴ * ((A+B) * A) * G.R by
      have hc' : (A+B) * G.Rᴴ = G.Rᴴ * (A+B) := by
        calc
          _ = G.Rᴴ * (G.R * (A+B)) * G.Rᴴ := by
            rw [← Matrix.mul_assoc G.Rᴴ, G.unit_left, Matrix.one_mul]
          _ = _ := by rw [hc.eq, Matrix.mul_assoc, Matrix.mul_assoc, G.unit_right, Matrix.mul_one]
      rw [show Z = G.Rᴴ * A * G.R by rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc',
        Matrix.mul_assoc G.Rᴴ (A+B) A], Cut.trace_conjugate G.unit_left]
  have h₁ : tauA (A * Z) = lam * tauA (Q * Q) := by
    have hq' : ptrS Z = lam • Q := h.contract
    rw [← trace_partial, partial_aux_mul, hq', Matrix.mul_smul, tauA_smul]
  have h₂ : tauA (B * A) = 0 := by
    rw [← trace_partial, ptrS_site_aux, hq, mul_zero, zero_smul, tauA, trace_zero, mul_zero]
  have h₃ : tauA (A * A) = tauA (Q * Q) := by
    rw [show A * A = auxHom ι (Fin d) (Q * Q) by rw [map_mul], Cut.trace_auxiliary]
  have h₄ : tauA (G.Phi Q 1 q) = tauA (B * Z) := by
    rw [Kpz.Rows.Gate.Phi, map_one, Matrix.mul_one, trace_partial]
  rw [Matrix.add_mul, Matrix.add_mul, tauA_add, tauA_add, h₁, h₂, h₃] at he
  rw [h₄]
  linear_combination he

lemma charge_current_overlap (h : G.ChargeGate Q q lam) (hh : q.IsHermitian) (hq : trace q = 0) :
    ⟪qv q 0, G.bn Q 0⟫_ℂ = (1-lam) * tauA (Q * Q) := by
  rw [G.inner_qv_bn h hq, ite_eq_left (le_refl _), Int.toNat_zero, pow_zero, one_mul,
    G.tauA_Phi_eq, hh.eq, charge_last h hq]

lemma charge_previous_overlap (h : G.ChargeGate Q q lam) (hq : trace q = 0) :
    ⟪qv q 0, G.bn Q (-1)⟫_ℂ = 0 := by
  rw [G.inner_qv_bn h hq, ite_eq_right (by norm_num : ¬ (0 : ℤ) ≤ -1)]

lemma charge_projection (h : G.ChargeGate Q q lam) :
    EL (Set.Iic (-1)) (G.bn Q 0) = lam • G.bn Q (-1) := by
  apply ext_coef
  intro w
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hw : SuppIn (Set.Iic (-1)) w
  · let k := Kpz.Setting.bd w + 1
    have hin : SuppIn (Iv (-(k : ℤ)) k) w := by
      intro x hx
      have h₀ := natAbs_le_bd (Finset.mem_coe.mp hx)
      have h₁ : x ≤ -1 := hw hx
      simp only [Iv, Set.mem_ofPred_eq, k]
      omega
    rw [EL, cproj_apply_pos _ hw, bn_apply, bn_apply, G.bnc_eq_cf h hin (by omega),
      G.bnc_eq_cf h hin (by omega), neg_add_cancel, zero_sub, show -((0 : ℤ) - 1) = 1 by norm_num,
      Int.toNat_one, pow_one, show (-1 : ℤ) - (0 - 1) = 0 by norm_num, Int.toNat_zero,
      pow_zero, one_mul]
  rw [EL, cproj_apply_neg _ hw, G.bn_mem (-1) w hw, mul_zero]

lemma previous_cut_pair (G : Gate ι d) (H : Gate κ d) (Q : Matrix ι ι ℂ) (P : Matrix κ κ ℂ) :
    ⟪G.bn Q (-1), H.bn P (-1)⟫_ℂ = ⟪G.bn Q 0, H.bn P 0⟫_ℂ := by
  rw [Cut.bn_translate G Q (-1), Cut.bn_translate H P (-1), (Sh (-1)).inner_map_map]

lemma displaced_cut_pair (h : H.ChargeGate P q mu) (G : Gate ι d) (Q : Matrix ι ι ℂ) :
    ⟪G.bn Q (-1), H.bn P 0⟫_ℂ = mu * ⟪G.bn Q 0, H.bn P 0⟫_ℂ := by
  rw [← inner_EL_of_mem (G.bn_mem (Q := Q) (-1)) _, charge_projection h, inner_smul_right,
    previous_cut_pair]

end Kpz.Profile.Scatter
