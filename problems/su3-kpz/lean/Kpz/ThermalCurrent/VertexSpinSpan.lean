import Kpz.ThermalCurrent.VertexSpan

/-!
# A physical spin through one gate

Conjugation by a skew unitary is a double commutator. The physical
part stays in the spin multiplet except for terms where the second
commutator hits a register coefficient.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

open scoped MatrixOrder ComplexOrder

variable {c : ℂ} {H : Fin N → Matrix α α ℂ} {Z : Fin n → Joint α d n}
    {ε : ℝ} {P : Obs d n} {X : Joint α d n}

def spins (V : Rep G (Fin d)) (i : Fin n) (a : Fin N) := loc i (V.T a)

theorem spins_comm (V : Rep G (Fin d)) (i : Fin n) (a b : Fin N) :
    adM (spins V i a) (spins V i b) =
      Complex.I • ∑ e, (G.f a b e : ℂ) • spins V i e := by
  simp only [spins,ad_apply,loc_mul_loc,← loc_sub,V.comm,loc_smul,loc_sum]

theorem LinearGate.ad_site (h : LinearGate V H c Z) (i : Fin n) (Y : Obs d n) :
    adM (Z i) (siteHom α _ Y) =
      ∑ a, auxHom α _ (H a) * siteHom α _ (adM (spins V i a) Y) := by
  rw [ad_skew,h i,map_add,map_sum,map_smul,
    ad_eq_zero (show siteHom α _ Y * 1 = 1 * siteHom α _ Y by simp),smul_zero,add_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ad_mul,ad_eq_zero (aux_site_comm _ _).symm,Matrix.zero_mul,zero_add,
    ← Matrix.mul_neg,ad_skew,neg_neg]
  simp only [spins,ad_apply,map_sub,map_mul]

theorem LinearGate.ad_spin (h : LinearGate V H c Z) (i : Fin n) (b : Fin N) :
    Multiplet (spins V i) (adM (Z i) (siteHom α _ (spins V i b))) := by
  rw [h.ad_site]
  refine Multiplet.sum fun a _ => Multiplet.left ?_ _
  rw [spins_comm,map_smul]
  exact (Multiplet.span _ _ _).smul _

theorem LinearGate.ad_spin_bracket (h : LinearGate V H c Z) (i : Fin n) (a b : Fin N) :
    Multiplet (spins V i) (adM (Z i) (siteHom α _ (adM (spins V i a) (spins V i b)))) := by
  rw [spins_comm]
  simp only [map_sum,map_smul]
  exact (Multiplet.sum fun e _ => (h.ad_spin i e).smul _).smul _

theorem Valid.double {τ : Type} [Fintype τ] [DecidableEq τ]
    {R : Matrix τ τ ℂ} (h : Valid R) (Y : Matrix τ τ ℂ) :
    Rᴴ * Y * R = Y + (1/2:ℂ) • adM R (adM R Y) := by
  have e : adM R (adM R Y) = -(Y + Y) - (R * Y * R + R * Y * R) := by
    rw [ad_apply,ad_apply, Matrix.mul_sub, Matrix.sub_mul,← Matrix.mul_assoc R R,
      Matrix.mul_assoc Y,h.square, Matrix.neg_mul, Matrix.mul_neg,Matrix.one_mul,
      Matrix.mul_one,← Matrix.mul_assoc R Y]
    abel
  rw [e,h.1,Matrix.neg_mul,← two_smul ℂ Y,← two_smul ℂ (R * Y * R),smul_sub,smul_neg,
    smul_smul,smul_smul]
  norm_num
  abel


variable [NeZero d]

theorem spins_bound (V : Rep G (Fin d)) (i : Fin n) (a : Fin N) :
    ‖spins V i a‖ ≤ ‖V.T a‖ := Kpz.Experiment.norm_loc_op_le _ _

theorem LinearGate.one_spin (h : LinearGate V H c Z) (hz : ∀ i, Valid (Z i))
    (hε : 0 ≤ ε) (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) (i : Fin n) (b : Fin N) :
    ∃ Y : Joint α d n, Multiplet (spins V i) Y ∧
      ‖(Z i)ᴴ * siteHom α _ (spins V i b) * Z i - Y‖ ≤ ε * (cost V)^2 * ‖V.T b‖ := by
  let M (a : Fin N) := siteHom α _ (adM (spins V i a) (spins V i b))
  let Y := ∑ a, auxHom α _ (H a) * adM (Z i) (M a)
  let E := ∑ a, adM (Z i) (auxHom α _ (H a)) * M a
  have hd := cost_nonneg V
  have he : ‖E‖ ≤ (ε * cost V) * (2 * cost V * ‖V.T b‖) := by
    rw [show 2 * cost V * ‖V.T b‖ = ∑ a, 2 * ‖V.T a‖ * ‖V.T b‖ by
      rw [cost,Finset.mul_sum,Finset.sum_mul], Finset.mul_sum]
    refine norm_sum_le_of_le _ fun a _ => (norm_mul_le _ _).trans ?_
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [ad_skew,norm_neg]
      exact h.aux_bound hc a i
    · exact (norm_siteHom _ _).trans ((ad_bound _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (spins_bound V i a) (by norm_num))
        (spins_bound V i b) (norm_nonneg _) (by positivity)))
  have hu : adM (Z i) (adM (Z i) (siteHom α _ (spins V i b))) = E + Y := by
    rw [h.ad_site,map_sum]
    simp only [E,Y,M,ad_mul,Finset.sum_add_distrib]
  have hy : Multiplet (spins V i) Y :=
    Multiplet.sum fun a _ => (h.ad_spin_bracket i a b).left _
  refine ⟨_,(Multiplet.site α (spins V i) b).add (hy.smul (1/2)),?_⟩
  rw [(hz i).double,hu,smul_add,add_sub_add_left_eq_sub,add_sub_cancel_right,norm_smul,
    show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  exact (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)

end Turn
end Kpz.ThermalCurrent
