import Kpz.ThermalState.InsertionDecay

/-!
# Ordinary exponential clustering for finite Gibbs states

There are no conditions on the strength or sign of the interaction.
The constants depend on the bond and on a bound for the absolute
inverse temperature. They do not depend on the volume, the supports
of the two observables, or which bonds are present.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {p a b t k : ℕ} {H : ℕ → Obs d n} {A W : Obs d n} {β M : ℝ}

omit [NeZero d] in
theorem connected_add_left (L : Obs d n) (β : ℝ) (X Y W : Obs d n) :
    connected L β (X+Y) W = connected L β X W + connected L β Y W := by
  rw [connected, connected, connected, Matrix.add_mul, gibbs_add, gibbs_add, add_mul]
  abel

omit [NeZero d] in
theorem connected_smul (L : Obs d n) (β : ℝ) (X W : Obs d n) (z : ℂ) :
    connected L β (z • X) W = z * connected L β X W := by
  rw [connected, connected, Matrix.smul_mul, gibbs_smul, gibbs_smul, mul_sub, mul_assoc]

theorem norm_connected (L : Obs d n) (β : ℝ) (hL : Lᴴ = L) (X W : Obs d n) :
    ‖connected L β X W‖ ≤ 2 * ‖X‖ * ‖W‖ := by
  rw [connected, two_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_gibbs_le _ _ _ hL).trans (norm_mul_le _ _)) ?_)
  rw [norm_mul]
  exact mul_le_mul (norm_gibbs_le _ _ _ hL) (norm_gibbs_le _ _ _ hL)
    (norm_nonneg _) (norm_nonneg _)

namespace Buffer
variable (B : Buffer M) (U : Cuts H β M)

/-- A clustering prefactor valid for all product observables. -/
def coeff := 2 + 8 * B.single

theorem two_le : 2 ≤ B.coeff := by
  unfold coeff
  linarith [B.single_pos]

theorem coeff_pos : 0 < B.coeff := (by norm_num : (0:ℝ) < 2).trans_le B.two_le

include U

theorem hermitian_decay (hw : After b W) (hb : b ≤ n) (hg : p + 2*t ≤ b)
    (hk : k < p) (hp : p < n) (ha : Before p A) (hh : Aᴴ = A) :
    ‖connected (H k) β A W‖ * B.q^t ≤ 4 * B.single * ‖A‖ * ‖W‖ := by
  by_cases hz : A = 0
  · subst A
    have h := norm_connected _ β (U.herm k) 0 W
    simp only [norm_zero, mul_zero, zero_mul] at h ⊢
    exact mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg B.qpos.le _)
  have hn := norm_pos_iff.mpr hz
  have hs := B.single_pos
  let I : Obs d n := ‖A‖ • (1 : Obs d n)
  have hi : Before p I := Avoid.one.real _
  have he : Iᴴ = I := by rw [show I = ‖A‖ • (1 : Obs d n) from rfl,
    conjTranspose_smul, star_trivial, conjTranspose_one]
  have hnI : ‖I‖ = ‖A‖ := by
    rw [show I = ‖A‖ • (1 : Obs d n) from rfl, norm_smul, norm_one, mul_one,
      Real.norm_of_nonneg hn.le]
  have h₁ := B.square_decay U hw hb hg hk hp (ha.add hi)
  have h₂ := B.square_decay U hw hb hg hk hp (ha.sub hi)
  have h₃ : ‖A+I‖ ≤ 2 * ‖A‖ := (norm_add_le _ _).trans_eq (by rw [hnI, two_mul])
  have h₄ : ‖A-I‖ ≤ 2 * ‖A‖ := (norm_sub_le _ _).trans_eq (by rw [hnI, two_mul])
  have hc : (A+I) * (A+I)ᴴ - (A-I) * (A-I)ᴴ = (4*‖A‖) • A := by
    rw [conjTranspose_add, conjTranspose_sub, hh, he]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, I,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub]
    rw [show (4:ℝ) = 1+1+1+1 by norm_num, add_mul, add_mul, add_mul, one_mul,
      add_smul, add_smul, add_smul]
    abel
  have hm : ‖connected (H k) β ((A+I) * (A+I)ᴴ - (A-I) * (A-I)ᴴ) W‖ * B.q^t ≤
      2 * B.single * (2 * ‖A‖)^2 * ‖W‖ + 2 * B.single * (2 * ‖A‖)^2 * ‖W‖ := by
    rw [connected_sub_left]
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
    rw [add_mul]
    exact add_le_add (h₁.trans (by gcongr)) (h₂.trans (by gcongr))
  rw [hc, ← Complex.coe_smul, connected_smul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_assoc (4*‖A‖)] at hm
  exact le_of_mul_le_mul_left (hm.trans_eq (by ring)) (by positivity : 0 < 4*‖A‖)

theorem connected_decay (hw : After b W) (hb : b ≤ n) (hg : p + 2*t ≤ b)
    (hk : k < p) (hp : p < n) (ha : Before p A) :
    ‖connected (H k) β A W‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖W‖ := by
  have h₁ : (A+Aᴴ)ᴴ = A+Aᴴ := by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have h₂ : (Complex.I • (A-Aᴴ))ᴴ = Complex.I • (A-Aᴴ) := by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_I, conjTranspose_sub,
      conjTranspose_conjTranspose, ← neg_sub, neg_smul, smul_neg, neg_neg]
  have hr := B.hermitian_decay U hw hb hg hk hp (ha.add ha.adjoint) h₁
  have hs := B.hermitian_decay U hw hb hg hk hp ((ha.sub ha.adjoint).smul _) h₂
  rw [connected_add_left] at hr
  rw [connected_smul, connected_sub_left, norm_mul, Complex.norm_I, one_mul,
    norm_smul, Complex.norm_I, one_mul] at hs
  have hz (z w : ℂ) : 2 * ‖z‖ ≤ ‖z+w‖ + ‖z-w‖ := by
    have ht := norm_add_le (z+w) (z-w)
    rw [show z+w+(z-w) = (2:ℂ)*z by ring, norm_mul, Complex.norm_ofNat] at ht
    exact ht
  have hbound := (mul_le_mul_of_nonneg_right
    (hz (connected (H k) β A W) (connected (H k) β Aᴴ W)) (pow_nonneg B.qpos.le t))
  rw [add_mul] at hbound
  have hpos := B.single_pos
  have hsum : ‖A+Aᴴ‖ ≤ 2*‖A‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, two_mul]
  have hdiff : ‖A-Aᴴ‖ ≤ 2*‖A‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, two_mul]
  have hr' : _ ≤ 4 * B.single * (2*‖A‖) * ‖W‖ := hr.trans (by gcongr)
  have hs' : _ ≤ 4 * B.single * (2*‖A‖) * ‖W‖ := hs.trans (by gcongr)
  unfold coeff
  linarith [show 0 ≤ ‖A‖ * ‖W‖ by positivity]

end Buffer

/-! ### The zero-field state -/

omit [NeZero d] in
theorem gibbs_scale (X : Obs d n) (β : ℝ) (A : Obs d n) : gibbs (β • X) 1 A = gibbs X β A := by
  rw [gibbs, partition, weight_scale, mul_one]
  rfl

omit [NeZero d] in
theorem connected_scale (X : Obs d n) (β : ℝ) (A W : Obs d n) : connected (β • X) 1 A W = connected X β A W := by
  rw [connected, connected, gibbs_scale, gibbs_scale, gibbs_scale]

theorem polarized_zero (η : Bond d) (S : Finset (Fin n)) (β : ℝ) (a b : ℕ) :
    polarized η S β 0 a b = β • bondEnergy η S := by
  rw [polarized, fieldSites_zero, sub_zero]

theorem conserves_zero (η : Bond d) : η.Conserves (0 : One d) := by
  rw [Bond.Conserves, loc_zero, loc_zero, add_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- Exponential clustering in the presence of a conserved field, with constants that do not depend on the field. -/
theorem polarized_decay (η : Bond d) (S : Finset (Fin n)) {f : One d} (hf : η.Conserves f) (hh : fᴴ = f) (B : Buffer M)
    (hβ : correctionBound η (β/2) ≤ M) {A W : Obs d (n+1)}
    (ha : Before a A) (hw : After b W) (hb : b ≤ n+1) (hg : t = 0 ∨ a + 2*t + 1 ≤ b) :
    ‖connected (polarized η S β f 0 (n+1)) 1 A W‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖W‖ := by
  by_cases hz : t = 0
  · rw [hz, pow_zero, mul_one]
    have hh' := B.two_le
    exact (norm_connected _ _ (polarized_herm η S β hh _ _) _ _).trans (by gcongr)
  have h := B.connected_decay (segment_cuts η S β hf hh hβ) hw hb (t := t) (p := a+1)
    (by omega) (k := 0) (by omega) (by omega) (ha.weaken (by omega))
  simpa only [fromSite_zero] using h

theorem finite_decay (η : Bond d) (S : Finset (Fin n)) (B : Buffer M)
    (hβ : correctionBound η (β/2) ≤ M) {A W : Obs d (n+1)}
    (ha : Before a A) (hw : After b W) (hb : b ≤ n+1) (hg : t = 0 ∨ a + 2*t + 1 ≤ b) :
    ‖connected (bondEnergy η S) β A W‖ * B.q^t ≤ B.coeff * ‖A‖ * ‖W‖ := by
  have h := polarized_decay η S (conserves_zero η) conjTranspose_zero B hβ ha hw hb hg
  rwa [polarized_zero, connected_scale] at h

end Kpz.ThermalState
