module

public import Quench.Potts.Torus.SquareRandomCluster
public import Quench.Potts.BarePowers

/-!
# The isotropic transfer at the bulk normalization

In the physical matrix a single edge has a scalar scale and a bond
ratio. Choosing both fixes the vacuum value, as well as the powers
on every other joint eigenline. In particular one can use partition
bounds before normalization by a vacuum eigenvalue.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Real Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P)

def bond (l : ℝ) := (2 * cos l)⁻¹

def scale (P : Bulk l) :=
  ‖amplitude l (1-1/2)‖ * exp (-(P.φ (1/2)).re / 2)

theorem bond_pos (hl : 0 ≤ l) (hl' : l < π/2) : 0 < bond l :=
  inv_pos.mpr (mul_pos zero_lt_two (Inversion.cos_pos hl hl'))

theorem scale_pos (P : Bulk l) (hl : 0 ≤ l) (hl' : l < π/2) : 0 < scale P :=
  mul_pos (norm_pos_iff.mpr (amplitude_ne hl hl' centre_strip)) (exp_pos _)

include D in
theorem bond_dual : q C * bond l ^ 2 = 1 := by
  rw [D.count, bond, inv_pow, mul_inv_cancel₀]
  exact pow_ne_zero _ (mul_pos zero_lt_two (Inversion.cos_pos D.ang D.acute)).ne'

theorem weight_centre (hl : 0 ≤ l) (hl' : l < π/2) :
    Inversion.weight l (1/2) = (bond l : ℂ) := by
  have h := Inversion.wave_ne hl hl' centre_strip
  rw [Inversion.weight, bond, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  conv_lhs => lhs; rw [← show (1:ℂ)-1/2 = 1/2 by ring]
  rw [div_mul_eq_div_div_swap, div_self h, one_div]

variable (Ω : Vacuum (finRotate n) C)

theorem vacuum_bare (P : Bulk l) (hl : 0 ≤ l) (hl' : l < π/2) :
    vacuum Ω (scale P) (bond l) = ‖Ω.line.bare P (1/2)‖^2 := by
  have hr := bond_pos hl hl'
  rw [vacuum, scale, mul_pow _ _ (2*n), ← exp_nat_mul, RowLine.bare, Ω.line.entire_eq hl hl' centre_strip,
    weight_centre hl hl', Ω.line_growth hr.le, norm_mul, norm_mul, norm_pow,
    Complex.norm_of_nonneg (Ω.growth_pos hr).le, Complex.norm_exp, Fintype.card_fin]
  simp only [Nat.cast_mul, Nat.cast_ofNat, Complex.mul_re, Complex.neg_re, Complex.natCast_re,
    Complex.neg_im, Complex.natCast_im, neg_zero, zero_mul, sub_zero]
  ring_nf

theorem transfer_pair (P : Bulk l) (hl : 0 ≤ l) (hl' : l < π/2) :
    (transfer C n (scale P) (bond l)).map Complex.ofReal =
      (vacuum Ω (scale P) (bond l) : ℂ) • pairMatrix Ω l (1/2) := by
  have hr := bond_pos hl hl'
  have h : ∀ (a : ℝ) (M : Matrix (Fin n → C) (Fin n → C) ℝ),
      (a • M).map Complex.ofReal = (a:ℂ) • M.map Complex.ofReal := by
    intro a M
    ext x y
    simp
  rw [transfer_eq, h]
  erw [Matrix.map_mul (f := Complex.ofRealHom),
    Matrix.map_pow _ Complex.ofRealHom, pairMatrix, entireRow_eq _ hl hl' centre_strip,
    Ω.line.entire_eq hl hl' centre_strip, weight_centre hl hl', Ω.line_growth hr.le,
    transfer_ofReal, smul_pow, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul]
  congr 1
  simp only [vacuum, Complex.ofReal_pow, Complex.ofReal_mul]
  have h₁ := amplitude_ne hl hl' centre_strip
  have h₂ := Complex.ofReal_ne_zero.mpr (Ω.growth_pos hr).ne'
  have hp := pow_ne_zero (2 * Fintype.card (Fin n)) h₁
  generalize amplitude l (1-1/2) ^ (2 * Fintype.card (Fin n)) = p at hp ⊢
  field_simp

include D

theorem transfer_bare (L : RowLine C (finRotate n)) :
    (transfer C n (scale P) (bond l)).map Complex.ofReal *ᵥ L.v =
      ((‖L.bare P (1/2)‖^2 : ℝ):ℂ) • L.v := by
  let Ω := ringVacuum C n
  rw [transfer_pair Ω P D.ang D.acute, smul_mulVec, L.pair_action,
    L.pairRow_centre Ω D.count D.ang D.acute, smul_smul, vacuum_bare Ω P D.ang D.acute,
    mul_comm, ← Complex.ofReal_mul, L.square_bare Ω P D.ang D.acute]

theorem trace_bulk (n m : ℕ) :
    unmarked C (scale P) (bond l) n m = rectangleTrace C P n m (1/2) := by
  obtain ⟨S⟩ := row_spectrum C n
  rw [unmarked, S.expansion D m (by norm_num)]
  apply Complex.ofReal_injective
  have h := S.eigen_trace _ (fun i => power_eigen (transfer_bare D (S.line i)) m)
  erw [← Matrix.map_pow _ Complex.ofRealHom] at h
  simpa [Matrix.trace,pow_mul] using h

omit D in
theorem vacuum_root (a : ℝ) {r : ℝ} (hq : q C * r^2 = 1) (hr : 0 < r) :
    ∃ i, (gram n a hq).root i = vacuum Ω a r := by
  let g := gram n a hq
  obtain ⟨i,hi⟩ : ∃ i, Ω.x ⬝ᵥ g.unit i ≠ 0 := by
    by_contra! h
    have e := (g.basis Ω.x).symm
    simp only [h, zero_smul, sum_const_zero] at e
    exact Ω.norm_pos.ne' (by rw [e,zero_dotProduct])
  apply Exists.intro i
  apply (mul_right_cancel₀ hi)
  have he := congrArg (fun v => v ⬝ᵥ g.unit i) (transfer_eigen Ω a hr)
  change (_ *ᵥ Ω.x) ⬝ᵥ _ = (_ • Ω.x) ⬝ᵥ _ at he
  have ht : transfer C n a r *ᵥ Ω.x = Ω.x ᵥ* transfer C n a r := by
    rw [← Matrix.mulVec_transpose,g.symmetric]
  rw [ht] at he
  rw [← Matrix.dotProduct_mulVec, g.eigen, dotProduct_smul, smul_dotProduct] at he
  exact he

omit D in
theorem vacuum_lower (a : ℝ) {r : ℝ} (hq : q C * r^2 = 1) (hr : 0 < r) (m : ℕ) :
    vacuum Ω a r ^ m ≤ unmarked C a r n m := by
  obtain ⟨i,hi⟩ := vacuum_root Ω a hq hr
  rw [unmarked,(gram n a hq).power_trace,← hi]
  exact single_le_sum (f := fun j => (gram n a hq).root j ^ m)
    (fun j _ => pow_nonneg ((gram n a hq).root_nonneg j) _) (mem_univ i)

end Quench.Potts.SpinTorus
