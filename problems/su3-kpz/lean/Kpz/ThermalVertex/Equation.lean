import Kpz.ThermalVertex.Poincare

/-!
# The Yangian exchange equation at a single site

The relative generator is the auxiliary action minus the physical
action. Conservation of their sum therefore gives a positive sign
for the first-order term in the expansion at large rapidity.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N : ℕ} {G : LieAlg N} {κ α : Type}
    [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G κ} {M : PairM α κ} {u : ℝ}

omit [DecidableEq κ] [DecidableEq α] in
theorem trace_right (M : PairM α κ) : ntr (trR M) = ntr M := by
  simp only [ntr,trace,diag_apply,trR_apply,Fintype.card_prod,Nat.cast_mul,
    Fintype.sum_prod_type,← Finset.mul_sum,mul_inv,← mul_assoc]

theorem gate_right [Nonempty α] (h : GateAt A V u M) : trR M = ntr M • (1 : Mat α) := by
  obtain ⟨z,hz⟩ := A.irred (trR M) (by
    intro b
    have h₁ := congrArg trR (h.total b).eq
    rw [siteL,siteR,mul_add,add_mul,trR_add,trR_add,trR_mul_kron,
      trR_kron_mul,trR_one_kron_comm] at h₁
    exact add_right_cancel h₁)
  rw [← trace_right,hz,ntr_smul,ntr_one,mul_one]

theorem coupling_right (A : Rep G α) (V : Rep G κ) : trR (pairX A V) = 0 := by
  rw [pairX,trR_sum]
  simp only [trR_kron,V.ntr_T,zero_smul,Finset.sum_const_zero]

theorem relative (A : Rep G α) (V : Rep G κ) (a : Fin N) :
    adM (pairX A V) (pairY A V a) = (2:ℂ) • adM (siteR V a) (pairX A V) := by
  have hx : adM (pairX A V) (siteL A a) = -adM (pairX A V) (siteR V a) := by
    rw [pair_ad_left,pair_ad_right]
    simp only [neg_mul,neg_smul,Finset.sum_neg_distrib]
  rw [pairY,map_sub,hx,ad_apply,ad_apply,two_smul]
  abel

/-- The factor of i/2 is included so that this product is contractive. -/
def jordan (X Y : Mat α) : Mat α := (Complex.I/2) • (X*Y + Y*X)

theorem equation (h : GateAt A V u M) (a : Fin N) :
    (u:ℂ) • adM (siteR V a) M = jordan (adM (siteR V a) (pairX A V)) M := by
  have he := h.intertwine a
  rw [relative] at he
  have hc := (h.total a).eq
  rw [jordan,ad_apply]
  simp only [pairY,mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc] at he hc
  linear_combination (norm := module) (1/2 : ℂ) • he - ((u:ℂ)/2) • hc

theorem ad_one (X : Mat α) : adM X 1 = 0 := by
  rw [ad_apply,Matrix.mul_one,Matrix.one_mul,sub_self]

theorem scalar_sub (X Y : Mat α) (z : ℂ) :
    adM X (Y - z • (1 : Mat α)) = adM X Y := by
  rw [map_sub,map_smul,ad_one,smul_zero,sub_zero]

theorem jordan_scalar (X Y : Mat α) (z : ℂ) :
    jordan X (Y - z • (1 : Mat α)) = jordan X Y - (z*Complex.I) • X := by
  simp only [jordan,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one]
  module

theorem subtract_equation (h : GateAt A V u M) (hu : u ≠ 0) (z : ℂ) (a : Fin N) :
    (u:ℂ) • adM (siteR V a) (M - z • (1 + (Complex.I/(u:ℂ)) • pairX A V)) =
      jordan (adM (siteR V a) (pairX A V)) (M - z • (1 : PairM α κ)) := by
  have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu
  rw [map_sub,map_smul,map_add,ad_one,zero_add,map_smul,smul_sub,equation h,jordan_scalar,
    smul_smul,smul_smul]
  congr 2
  field_simp

theorem scalar_term [Nonempty α] [Nonempty κ] (h : GateAt A V u M) :
    trR (M - ntr M • (1 : PairM α κ)) = 0 := by
  rw [trR_sub,gate_right h,trR_smul,trR_one,sub_self]

theorem remainder_term [Nonempty α] [Nonempty κ] (h : GateAt A V u M) :
    trR (M - ntr M • (1 + (Complex.I/(u:ℂ)) • pairX A V)) = 0 := by
  rw [trR_sub,gate_right h,trR_smul,trR_add,trR_one,trR_smul,
    coupling_right,smul_zero,add_zero,sub_self]

end Kpz.ThermalVertex
