import Kpz.ThermalPressure.LazyCellEnergy

/-!
# Tracial channel steps and the commutator of their sum
-/

noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Kpz.Profile.Casimir
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.HalfLine

namespace OddCell

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {M B X Y Z : Matrix α α ℂ} {r D c ε : ℝ}

open Kpz.Yangian Kpz.Rows Kpz.Rows.Gate Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open Kpz.Yangian.Cells

variable {d m j : ℕ} [NeZero d] {R : Gate α d}

local notation "C" => Kpz.ThermalCurrent.Quadratic.singleton


lemma step_error (R : Gate α d) (m : ℕ) [NeZero m] (X : Matrix α α ℂ) (hj : j < m) :
    hn (R.R * auxHom α (Fin d) ((C R ^ (j + 1)) X) -
      auxHom α (Fin d) ((C R ^ j) X) * R.R) ≤ Real.sqrt d * size (cellGate R m) X := by
  let Y := (C R ^ j) X
  have he : R.Rᴴ * (R.R * auxHom α (Fin d) ((C R ^ (j + 1)) X) -
      auxHom α (Fin d) ((C R ^ j) X) * R.R) =
      -(vcj R.R Y - Quadratic.center (vcj R.R Y)) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc R.Rᴴ R.R,R.unit_left,one_mul,← Matrix.mul_assoc,
      _root_.pow_succ',mul_apply_eq_comp,neg_sub,Quadratic.center_apply,singleton_formula,
      vcj_apply]
    rfl
  rw [← hn_mul_unitary_left R.unit_right,he,hn_neg]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) size_nonneg)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have h := mul_le_mul_of_nonneg_left (step_loss R m X hj) (Nat.cast_nonneg (α:=ℝ) d)
  change (d:ℝ)*(hn Y^2 - hn (C R Y)^2) ≤ _ at h
  linarith only [h,Quadratic.singleton_square R Y]

lemma sum_size (R : Gate α d) (m : ℕ) [NeZero m] (X : Matrix α α ℂ) :
    size R (∑ i ∈ range m, (C R ^ i) X) ≤ (m+1:ℝ)*size (cellGate R m) X := by
  let U := fun j : ℕ => auxHom α (Fin d) ((C R ^ j) X)
  let E := fun j : ℕ => R.R * U (j+1) - U j * R.R
  let S := ∑ i ∈ range m, (C R ^ i) X
  have he : R.Rᴴ * (R.R * (U m - U 0) - ∑ i ∈ range m, E i) = defect R S := by
    have hsum : ∑ i ∈ range m, U (i+1) = (∑ i ∈ range m, U i) + U m - U 0 := by
      rw [← sum_range_succ]
      exact eq_sub_of_add_eq (sum_range_succ' U m).symm
    have hs : ∑ i ∈ range m, U i = auxHom α (Fin d) S := (map_sum _ _ _).symm
    have hp : R.R * (U m - U 0) - ∑ i ∈ range m, E i =
        auxHom α (Fin d) S * R.R - R.R * auxHom α (Fin d) S := by
      dsimp only [E]
      rw [sum_sub_distrib,← Matrix.mul_sum,← Matrix.sum_mul,hsum,hs,Matrix.mul_sub,
        Matrix.mul_sub,Matrix.mul_add]
      abel
    rw [hp, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc R.Rᴴ R.R, R.unit_left,
      one_mul,defect]
  change hn (defect R S) / Real.sqrt d ≤ _
  rw [← he,hn_mul_unitary_left R.unit_right,div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos d)))]
  apply (sub_hn _ _).trans
  have hc : hn (R.R * (U m - U 0)) ≤ Real.sqrt d * size (cellGate R m) X := by
    have hm : R.Rᴴ * R.Rᴴᴴ = 1 := by rw [conjTranspose_conjTranspose,R.unit_left]
    have h' := hn_mul_unitary_left (N:=U m-U 0) hm
    rw [conjTranspose_conjTranspose] at h'
    rw [h']
    dsimp only [U]
    rw [← map_sub,hn_auxHom,Fintype.card_fin,pow_zero]
    exact mul_le_mul_of_nonneg_left (period_error R m X) (Real.sqrt_nonneg _)
  have ht : hn (∑ i ∈ range m, E i) ≤ m * (Real.sqrt d * size (cellGate R m) X) := by
    refine (hn_sum_le _ _).trans ?_
    simpa only [sum_const,card_range,nsmul_eq_mul] using Finset.sum_le_sum
      (s:=range m) (f:=fun i => hn (E i)) (g:=fun _ => Real.sqrt d * size (cellGate R m) X)
      (fun i hi => step_error R m X (mem_range.mp hi))
  linarith only [hc,ht]

variable {N : ℕ} {A : Fin N → Matrix α α ℂ} {P : Fin N → One d} {U : ℝ}

omit [NeZero d] [Nonempty α] in
lemma single_covariant
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (i : Fin N) (X : Matrix α α ℂ) : C R (adM (A i) X) = adM (A i) (C R X) := by
  change ThermalCurrent.contract 1 (vcj R.R (adM (A i) X)) =
    adM (A i) (ThermalCurrent.contract 1 (vcj R.R X))
  rw [vcj_adM (T:=A) (D:=P) R.unit_left R.unit_right (fun j => (hR j).eq)]
  exact contract_ad _ _ _ (Commute.one_left (P i))

omit [NeZero d] [Nonempty α] in
lemma power_covariant
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (j : ℕ) (i : Fin N) (X : Matrix α α ℂ) :
    (C R ^ j) (adM (A i) X) = adM (A i) ((C R ^ j) X) := by
  induction j with
  | zero => rw [pow_zero]; rfl
  | succ j ih =>
    rw [_root_.pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,single_covariant hR]

lemma sum_gap (m : ℕ) [NeZero m]
    (hR : ∀ i, Commute R.R (auxHom α (Fin d) (A i) + siteHom α (Fin d) (P i)))
    (hg : AdjointGap R A U) (hu : 0 ≤ U) (F : Module.End ℂ (Matrix α α ℂ))
    (hF : ∀ i X, F (adM (A i) X) = adM (A i) (F X))
    (hX : X ∈ Submodule.span ℂ (Set.range A)) :
    hn (∑ i ∈ range m, (C R ^ i) (F X)) ≤ U * ((m+1:ℝ) * size (cellGate R m) (F X)) := by
  let L := ∑ i ∈ range m, (C R ^ i) * F
  have hL (j : Fin N) (Y : Matrix α α ℂ) : L (adM (A j) Y) = adM (A j) (L Y) := by
    simp only [L,LinearMap.sum_apply,mul_apply_eq_comp,hF,power_covariant hR,map_sum]
  have h := hg L hL _ hX
  rw [size_factor,normalizedHS,← mul_div_assoc] at h
  have e := (div_le_div_iff_of_pos_right (Real.sqrt_pos.2
    (Nat.cast_pos.2 (Fintype.card_pos (α:=α))))).mp h
  simp only [L,LinearMap.sum_apply,mul_apply_eq_comp] at e
  exact e.trans (mul_le_mul_of_nonneg_left (sum_size R m (F X)) hu)


end OddCell

end Kpz.ThermalPressure.HalfLine
