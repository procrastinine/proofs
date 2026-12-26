import Kpz.Graded.Stagger
import Kpz.Setting.OpenChain
import Kpz.LaxFamily.ChargeConj
import Kpz.Fibre.WardSym

/-!
# Equality of spin and current spectra under reversal of the grading

The alternating rotation reverses time in every open volume. Passing to
the thermodynamic limit and using reflection removes the time reversal.
The Ward identity determines the current at nonzero momentum, and weak
continuity determines it at zero.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound Kpz.Singlet
open Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Kpz.Graded

variable {d : ℕ} [NeZero d] (odd : Fin d → Prop) [DecidablePred odd]

private lemma stagger_exp (b : ℤ) (L : ℕ) (t : ℝ) :
    stagger odd L * expI ((bond odd).HZ b L) t * stagger odd L =
      expI ((bond (opposite odd)).HZ b L) (-t) := by
  have hu : stagger odd L * (stagger odd L)ᴴ = 1 := by rw [stagger_star, stagger_sq]
  have h := Kpz.LaxFamily.expI_conj hu ((bond odd).HZ b L) t
  rw [stagger_star, stagger_HZ] at h
  simpa only [expI, smul_neg, neg_smul] using h

variable {odd} {q : Matrix (Fin d) (Fin d) ℂ}

lemma stagger_evolution (hq : Block odd q) (b : ℤ) {L : ℕ} (i : Fin L) (t : ℝ) :
    stagger odd L * evo ((bond odd).HZ b L) t (loc i q) * stagger odd L =
      evo ((bond (opposite odd)).HZ b L) (-t) (loc i q) := by
  rw [evo, stagger_mul, stagger_mul, stagger_exp, stagger_exp, stagger_charge hq]
  rfl

private lemma pair_stagger (hq : Block odd q) (b : ℤ) {L : ℕ} (i j : Fin L) (t : ℝ) :
    ⟪emb b L (loc i q), (bond odd).UΛ b L t (emb b L (loc j q))⟫_ℂ =
      ⟪emb b L (loc i q), (bond (opposite odd)).UΛ b L (-t) (emb b L (loc j q))⟫_ℂ := by
  rw [← Bond.emb_evo, ← Bond.emb_evo, inner_emb, inner_emb, ← stagger_evolution hq]
  have h : stagger odd L * (loc i q)ᴴ * stagger odd L = (loc i q)ᴴ := by
    have he := congrArg Matrix.conjTranspose (stagger_charge hq i)
    rw [conjTranspose_mul, conjTranspose_mul, stagger_star, ← Matrix.mul_assoc] at he
    exact he
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (stagger odd L), ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

theorem ct_opposite (hq : Block odd q) (t : ℝ) (x : ℤ) :
    (bond odd).ct q t x = (bond (opposite odd)).ct q t x := by
  rw [← Bond.ct_neg (η := bond (opposite odd)) bond_reflection]
  have he : ⟪qv q x, (bond odd).U t (qv q 0)⟫_ℂ =
      ⟪qv q x, (bond (opposite odd)).U (-t) (qv q 0)⟫_ℂ := by
    have h₁ := (tendsto_const_nhds (x := qv q x)).inner (𝕜 := ℂ)
      ((bond odd).tendsto_UΛ t (qv q 0))
    have h₂ := (tendsto_const_nhds (x := qv q x)).inner (𝕜 := ℂ)
      ((bond (opposite odd)).tendsto_UΛ (-t) (qv q 0))
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [eventually_ge_atTop x.natAbs] with n hn
    have hw (y : ℤ) (hy : y.natAbs ≤ n) :
        qv q y = emb (-(n:ℤ)) (2*n+1) (loc ⟨(y - -(n : ℤ)).toNat, by omega⟩ q) := by
      have hm : qv q y ∈ HL (Iv (-(n:ℤ)) (2*n+1)) :=
        HL_mono (Iv_subset (by omega) (by push_cast; omega)) (qv_mem _)
      have h := emb_eq_of_mem hm
      rw [toMat_qv (by omega) (by push_cast; omega)] at h
      exact h.symm
    rw [hw x hn, hw 0 (by simp)]
    exact pair_stagger hq _ _ _ _
  rw [Bond.ct, Bond.ct, he]

theorem Sk_opposite (hq : Block odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) (k : ℝ) :
    (bond odd).Sk q k = (bond (opposite odd)).Sk q k := by
  apply Measure.ext_of_charFun
  funext t
  rw [Bond.charFun_Sk_eq bond_reflection hH hne h0, Bond.charFun_Sk_eq bond_reflection hH hne h0]
  simp_rw [ct_opposite hq]

omit [NeZero d] [DecidablePred odd] in
lemma Block.opposite (hq : Block odd q) : Block (Graded.opposite odd) q :=
  fun a b hab => not_congr (hq a b hab)

private lemma current_of_spin {η η' : Bond d} (hc : η.Conserves q) (hc' : η'.Conserves q)
    (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) (hs : ∀ k, η.Sk q k = η'.Sk q k) (k : ℝ) :
    η.Ik q k = η'.Ik q k := by
  have hcont {B : Bond d} (h : B.Conserves q) (t : ℝ) :
      Continuous (fun p : ℝ => charFun (B.Ik q p) t) := by
    simp_rw [B.charFun_Ik h]
    have hx : B.xv q ∈ L0 d := B.xv_mem_L0 h
    simpa only [Function.comp_def] using (B.continuous_phi hx hx.1).comp (show Continuous (fun p : ℝ => (p,t)) by fun_prop)
  apply Measure.ext_of_charFun
  funext t
  refine congrFun (((hcont hc t).ae_eq_iff_eq volume (hcont hc' t)).mp ?_) k
  filter_upwards [Kpz.Fibre.ae_Dk_ne_zero] with p hp
  have h : ENNReal.ofReal (Dk p ^ 2) • η.Ik q p = ENNReal.ofReal (Dk p ^ 2) • η'.Ik q p := by
    rw [← η.Sk_ward hc hH hne h0, ← η'.Sk_ward hc' hH hne h0, hs]
  have he := congrArg (fun μ : Measure ℝ => charFun μ t) h
  simp only [Kpz.Fibre.charFun_smul', ENNReal.toReal_ofReal (sq_nonneg _)] at he
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hp)) he

theorem Ik_opposite (hq : Block odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) (k : ℝ) :
    (bond odd).Ik q k = (bond (opposite odd)).Ik q k := by
  have hc := bond_conserves hq
  have hc' := bond_conserves hq.opposite
  exact current_of_spin hc hc' hH h0 hne (Sk_opposite hq hH h0 hne) k

end Kpz.Graded
