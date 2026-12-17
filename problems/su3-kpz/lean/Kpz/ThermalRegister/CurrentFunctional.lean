import Kpz.ThermalRegister.CurrentSingle

/-!
# The two-difference current functional

The matrix estimates on the physical block imply the two current
bounds in both the symmetrized pairing and the ordinary complex
pairing. Positivity and normalization of the block density suffice
here. The register density only needs the two derivative estimates.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)
variable {s : ℕ} {h₀ u C K : ℝ} {P : Quadratic V α s h₀}
    {H : Mat α} {W : Obs d n} (j : Obs d n)

def symm (W j X : Obs d n) := (ntr (W * (j*X)) + ntr (W * (X*j))) / 2

def functional (R : Gate α d) (H : Mat α) (W j : Obs d n) (Z : Mat α) :=
  symm W j (multiple R Z H univ)

lemma symm_bound (hp : 0 ≤ W) (hn : ntr W = 1) (X : Obs d n) :
    ‖symm W j X‖ ≤ ‖j‖ * ‖X‖ := by
  rw [symm,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ((add_le_add
    ((state_estimate hp hn _).trans (norm_mul_le _ _))
    ((state_estimate hp hn _).trans (norm_mul_le _ _))).trans_eq ?_)
  ring

omit [NeZero d] in
lemma symm_error (W X Y : Obs d n) (c : ℝ) :
    symm W j (X - (c:ℂ) • Y) = symm W j X - (c:ℂ) * symm W j Y := by
  simp only [symm,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,ntr_sub,ntr_smul]
  ring

omit [NeZero d] in
lemma symm_real (hp : 0 ≤ W) (hj : jᴴ=j) {X : Obs d n} (hx : Xᴴ=X) :
    symm W j X = ((ntr (W * (j*X))).re : ℂ) := by
  have hw : Wᴴ=W := IsSelfAdjoint.of_nonneg hp
  have h : ntr (W * (X*j)) = star (ntr (W * (j*X))) := by
    rw [← ntr_conjTranspose,conjTranspose_mul,conjTranspose_mul,hx,hj,hw,ntr_mul_comm]
  rw [symm,h,Complex.star_def,Complex.add_conj]
  push_cast
  ring

variable [Nonempty α] (hs : 1 ≤ s)
    (hex : Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) C (P.gate u) (leading P))
    (hk : 0 ≤ K) (hH : Smooth (alphabet P) (s:ℝ)⁻¹ (H-1) (K*((s:ℝ)/u)^2))

include hex hk hH

theorem functional_norm (hp : 0 ≤ W) (hn : ntr W = 1) (Z : Mat α) :
    ‖functional (P.gate u) H W j Z‖ ≤
      ‖j‖ * (((s:ℝ)⁻¹)^2 * ((s:ℝ)/u)^3 * normalizedHS Z * envelope d n C K ((s:ℝ)/u)) :=
  (symm_bound j hp hn _).trans
    (mul_le_mul_of_nonneg_left (hex.multiple_size hk hH Z n) (norm_nonneg _))

include hs in
theorem physical_error (v : Fin N → ℝ) (n : ℕ) :
    ‖multiple (P.gate u) (generator P v) H (univ : Finset (Fin n)) -
      (multiplier P u:ℂ) • Kpz.Yangian.ordered V (V.act v) n‖ ≤
      ((s:ℝ)⁻¹)^2 * ((s:ℝ)/u)^4 * normalizedHS (generator P v) *
        envelope d n C K ((s:ℝ)/u) := by
  rw [← generator_coefficient P hs]
  exact hex.multiple_error hk hH _ _

include hs in
theorem functional_error (hp : 0 ≤ W) (hn : ntr W = 1) (hj : jᴴ=j) (v : Fin N → ℝ) :
    ‖functional (P.gate u) H W j (generator P v) -
      (multiplier P u:ℂ) * ((ntr (W * (j * Kpz.Yangian.ordered V (V.act v) n))).re:ℂ)‖ ≤
      ‖j‖ * (((s:ℝ)⁻¹)^2 * ((s:ℝ)/u)^4 * normalizedHS (generator P v) *
        envelope d n C K ((s:ℝ)/u)) := by
  rw [functional,← symm_real j hp hj (ordered_herm V (V.act_herm v) n),← symm_error]
  exact (symm_bound j hp hn _).trans
    (mul_le_mul_of_nonneg_left (physical_error hs hex hk hH v n) (norm_nonneg _))

end Kpz.ThermalRegister.Response

