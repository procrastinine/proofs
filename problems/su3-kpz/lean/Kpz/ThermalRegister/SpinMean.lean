import Kpz.ThermalRegister.SpinReflectBound

/-!
# Contraction with the mixed Casimir

Total spin and the mixed Casimir are fixed under conjugation. This
determines the linear term up to the overlap of the site generators
before and after the gate. Its cost is bounded by the physical
Casimir, uniformly in the auxiliary representation.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d]

lemma left_spin_sum (A : Rep S.𝔤 α) :
    ∑ b, hn (siteL (κ:=Fin d) A b)^2 = N*A.cT*hn (1 : PairM α (Fin d))^2 := by
  simpa only [Matrix.one_mul] using right_sum (left_herm A) (register_square A)
    (1 : PairM α (Fin d))

lemma right_spin_sum (S : Setting N d) :
    ∑ b, hn (siteR (ι:=α) S.V b)^2 = N*S.V.cT*hn (1 : PairM α (Fin d))^2 := by
  simpa only [Matrix.one_mul] using right_sum (right_herm S) (site_square S)
    (1 : PairM α (Fin d))

lemma mixed_size (A : Rep S.𝔤 α) :
    hn (Xof A)^2 = S.V.cT*(N*A.cT)*hn (1 : PairM α (Fin d))^2 := by
  have he := hn_aux (ι:=Fin d) (1:Matrix α α ℂ)
  rw [map_one,Fintype.card_fin] at he
  simpa only [map_one,Matrix.mul_one,he] using pair_product A (1:Matrix α α ℂ)

lemma spin_sum (A : Rep S.𝔤 α) {Z : Fin N → PairM α (Fin d)} {z : ℂ}
    (hz : ∀ b, trR (Z b) = z • A.T b) :
    ∑ b, ip (siteL A b) (Z b) =
      z.re * (N*A.cT*hn (1 : PairM α (Fin d))^2) := by
  rw [← left_spin_sum, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change ip (auxHom α _ (A.T b)) (Z b) = z.re * hn (auxHom α (Fin d) (A.T b))^2
  rw [ip_aux,hz,ip_complex,hn_aux,Fintype.card_fin]
  ring

def siteOverlap (R : Gate α d) (S : Setting N d) :=
  ∑ b, moved R S.V b * siteR S.V b

theorem moved_product (hr : Rotates R A S.V) (hX : Commute R.R (Xof A)) :
    ∑ b, moved R S.V b * siteL A b =
      Xof A + ((N*S.V.cT:ℝ):ℂ) • 1 - siteOverlap R S := by
  have hs : ∑ b, siteR S.V b * siteL A b = Xof A := by
    simp only [siteL,siteR,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,Xof]
  have ht (b : Fin N) :
      moved R S.V b * siteL A b =
        push R (siteR S.V b * siteL A b) + push R (siteR S.V b * siteR S.V b) -
          moved R S.V b * siteR S.V b := by
    rw [eq_sub_iff_add_eq,← Matrix.mul_add,push_mul,push_mul,← Matrix.mul_add,
      push_commutes hr b,moved]
  simp_rw [ht]
  rw [sum_sub_distrib,sum_add_distrib,← map_sum,← map_sum,hs,site_square,
    push_fix hX,map_smul,push_fix (Commute.one_right _),siteOverlap]

theorem mixed_mean (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    {z : ℂ} (hz : ∀ b, trR (Xof A * moved R S.V b) = z • A.T b) :
    z.re * (N*A.cT*hn (1 : PairM α (Fin d))^2) =
      hn (Xof A)^2 - ip (Xof A) (siteOverlap R S) := by
  have h₁ (b : Fin N) :
      ip (siteL A b) (Xof A * moved R S.V b) =
        ip (Xof A) (moved R S.V b * siteL A b) := by
    rw [ip,ip,pairing,pairing,left_herm,Xof_herm,Matrix.trace_mul_comm,Matrix.mul_assoc]
  have hz' : ip (Xof A) 1 = 0 := by
    simpa only [map_one, Matrix.mul_one] using pair_zero A (1:Matrix α α ℂ)
  have h₀ (D E F : PairM α (Fin d)) : ip D (E+F) = ip D E + ip D F := by
    rw [ip_comm,ip_add,ip_comm E,ip_comm F]
  rw [← spin_sum A (Z:=fun b => Xof A * moved R S.V b) hz]
  simp_rw [h₁]
  rw [← ip_sum',moved_product hr hX,ip_sub',h₀,ip_scale',hz',mul_zero,add_zero,ip_self]

theorem overlap_estimate (R : Gate α d) (S : Setting N d) :
    hn (siteOverlap R S)^2 ≤ (N*S.V.cT)^2 * hn (1 : PairM α (Fin d))^2 := by
  refine (right_cauchy (right_herm S) (site_square S) (moved R S.V)).trans_eq ?_
  simp only [moved,push_hn,right_spin_sum]
  ring

/-- The coefficient is close to the physical normalization for large registers. -/
theorem mixed_lower (hr : Rotates R A S.V) (hX : Commute R.R (Xof A))
    {z : ℂ} (hz : ∀ b, trR (Xof A * moved R S.V b) = z • A.T b)
    (ha : 0 < N*A.cT) {δ : ℝ} (hδ : 0 ≤ δ) (hs : (N*S.V.cT)^2 ≤ δ^2*(S.V.cT * (N*A.cT))) :
    (1-δ)*S.V.cT ≤ z.re := by
  have hv : 0 < hn (1:PairM α (Fin d)) := lt_of_le_of_ne (hn_nonneg _)
    (fun h => one_ne_zero (hn_eq_zero h.symm))
  have he : hn (siteOverlap R S) ≤ δ*hn (Xof A) := by
    apply (pow_le_pow_iff_left₀ (hn_nonneg _) (mul_nonneg hδ (hn_nonneg _)) two_ne_zero).mp
    rw [mul_pow,mixed_size,← mul_assoc]
    exact (overlap_estimate R S).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  have hu := (ip_upper (Xof A) (siteOverlap R S)).trans
    (mul_le_mul_of_nonneg_left he (hn_nonneg _))
  apply le_of_mul_le_mul_right _ (mul_pos ha (sq_pos_of_pos hv))
  rw [mixed_mean hr hX hz]
  have hm := mixed_size (S:=S) A
  rw [show (1-δ)*S.V.cT*(N*A.cT*hn (1:PairM α (Fin d))^2) = (1-δ)*hn (Xof A)^2 by rw [hm]; ring]
  linarith only [hu]

end Casimir

end Kpz.ThermalRegister
