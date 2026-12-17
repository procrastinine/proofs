import Kpz.ThermalRegister.JointReality

/-!
# Spin covariance of a current scattered through a correlated block

The covariance of the current and of the scattering vertex combine
to give an intertwiner into the auxiliary algebra. In the
multiplicity-free case it has to be a multiple of the auxiliary spin.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian Kpz.Experiment Kpz.Singlet

open Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
  {N d n o : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}
  {η : Bond d} {R : Gate α d} {P : Obs d n}

theorem current_ad {p : One d} (hc : η.Conserves p) (h : o+2 ≤ n) (q : One d) :
    adM (sumSpin p n) (padL d 0 n o 2 (η.jcur2 q)) =
      padL d 0 n o 2 (η.jcur2 (adM p q)) := by
  let j : Fin n := ⟨o+1, by omega⟩
  have hs : Commute (padL d 0 n o 2 η.h) (sumSpin p n) := by
    have ht := η.bondF_comm_total hc 0 n o
    rw [Bond.bondF, dite_eq_left (by omega), sub_zero, Int.toNat_natCast] at ht
    exact ht
  have hk (u : One d) : padL d 0 n o 2 (η.jcur2 u) =
      Complex.I • adM (padL d 0 n o 2 η.h) (loc j u) := by
    rw [Bond.jcur2, map_smul, map_sub, padL_mul h, padL_mul h,
      padL_loc h 0 1 j (by simp [j]), ad_apply]
  rw [hk, hk, map_smul, ad_comm hs.symm.eq, sumSpin, total_ad]

/-- The current at offset `o` seen at the register output, with the physical
spins averaged over the prescribed block. -/
def currentOut (η : Bond d) (R : Gate α d) (P : Obs d n) (o : ℕ) :
    One d →ₗ[ℂ] Matrix α α ℂ where
  toFun q := contract P (R.Ugᴴ * siteHom _ _ (padL d 0 n o 2 (η.jcur2 q)) * R.Ug)
  map_add' q r := by
    have h : η.jcur2 (q + r) = η.jcur2 q + η.jcur2 r := by
      rw [Bond.jcur2, Bond.jcur2, Bond.jcur2, loc_add, add_mul, mul_add, add_sub_add_comm,
        smul_add]
    rw [h, map_add, map_add, mul_add, add_mul, map_add]
  map_smul' c q := by
    have h : η.jcur2 (c • q) = c • η.jcur2 q := by
      rw [Bond.jcur2, Bond.jcur2, loc_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub,
        smul_comm]
    rw [h, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply]

theorem currentOut_apply (η : Bond d) (R : Gate α d) (P : Obs d n) (o : ℕ) (q : One d) :
    currentOut η R P o q =
      contract P (R.Ugᴴ * siteHom _ _ (padL d 0 n o 2 (η.jcur2 q)) * R.Ug) := rfl

theorem sweep_ad {p : One d} {X : Matrix α α ℂ}
    (hr : Commute R.R (auxHom α (Fin d) X + siteHom α _ p))
    (hp : Commute P (sumSpin p n)) (Y : Obs d n) :
    contract P (R.Ugᴴ * siteHom _ _ (adM (sumSpin p n) Y) * R.Ug) =
    adM X (contract P (R.Ugᴴ * siteHom _ _ Y * R.Ug)) := by
  let D := auxHom α (Cfg d n) X + siteHom α _ (sumSpin p n)
  have hg : Commute R.Ug D := sweep_commutes hr n
  have hl : adM D R.Ugᴴ = 0 :=
    sub_eq_zero.mpr (comm_conjTranspose_of_unitary R.Ug_unitary.2 hg).symm.eq
  have ht : adM D R.Ug = 0 := sub_eq_zero.mpr hg.symm.eq
  have hy : adM D (siteHom α _ Y) = siteHom α _ (adM (sumSpin p n) Y) := by
    rw [ad_apply, ad_apply, map_sub, map_mul, map_mul]
    unfold D
    rw [add_mul, mul_add, aux_site_comm, add_sub_add_left_eq_sub]
  rw [← contract_ad P _ X hp, ad_mul, ad_mul]
  simp only [D, hl, ht, hy, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

theorem currentOut_ad (hr : Rotates R A V) (hp : SpinInvariant V P)
    (hc : ∀ a, η.Conserves (V.T a)) (h : o+2 ≤ n) (b : Fin N) (q : One d) :
    currentOut η R P o (adM (V.T b) q) =
      adM (A.T b) (currentOut η R P o q) := by
  rw [currentOut_apply, currentOut_apply, ← current_ad (hc b) h]
  exact sweep_ad (hr b) (hp b) _

theorem currentOut_spin (hr : Rotates R A V) (hp : SpinInvariant V P)
    (hc : ∀ a, η.Conserves (V.T a)) (h : o+2 ≤ n)
    (Sec : LaxData.Sectors A.T) (ha : A.cT ≠ 0) :
    ∃ z : ℂ, ∀ v, currentOut η R P o (V.act v) = z • A.act v := by
  let E := currentOut η R P o ∘ₗ V.lc ∘ₗ Covariant.coeff A
  have hE : Covariant A E := by
    intro b
    refine LinearMap.ext fun X => ?_
    have hh := Covariant.coeff_ad A (Pi.single b 1) X
    have hj := V.comm_act_lc (Pi.single b 1) (Covariant.coeff A X)
    simp only [Rep.act_single_smul, Complex.ofReal_one, one_smul] at hh hj
    change currentOut η R P o (V.lc (Covariant.coeff A (adM (A.T b) X))) =
      adM (A.T b) (currentOut η R P o (V.lc (Covariant.coeff A X)))
    rw [hh, ← currentOut_ad hr hp hc h, ad_apply, hj]
  obtain ⟨z,hz⟩ := hE.act Sec ha
  refine ⟨(A.cT:ℂ)⁻¹ * z, fun v => ?_⟩
  have hh := hz v
  simp only [E, LinearMap.comp_apply, A.act_eq_lc, Covariant.coeff_lc, map_smul] at hh
  rw [mul_smul, A.act_eq_lc, ← hh, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha),
    V.act_eq_lc]

variable {S : Setting N d} {ι : ℕ → Type} [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)]
  {F : LaxData S ι} {s : ℕ}

theorem rotates_lax (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ) :
    Rotates (laxGate F h₁ s hs u) (F.aux s) S.V := by
  intro b
  rw [commute_iff_eq, laxGate_R, laxR_eq, auxHom_apply, siteHom_apply]
  exact Rof_comm_of (F.aux s) _ _ _ _ _ (Xof_comm_E (F.aux s) b)

end Kpz.ThermalRegister
