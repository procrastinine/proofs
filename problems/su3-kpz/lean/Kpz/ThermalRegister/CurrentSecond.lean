import Kpz.ThermalRegister.CurrentFirst

/-!
# The commutator at the second selected site

At this point the first weight is already of second order. The
second update contributes a third power of the expansion parameter
and a second commutator. Both gains persist in the error estimate.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

def cubic (A : PairM α (Fin d)) (p q : Index d) : Mat α :=
  adM (entry q.2.1 q.2.2 A)
    (quadratic A p * entry q.1.1 q.1.2 (1 : PairM α (Fin d)))

def secondError (C K : ℝ) :=
  8*C^2*firstSize C K + 4*C*firstError C K + 2*C^3

def secondSize (C K : ℝ) := secondError C K + 2*C^3

lemma second_nonneg (hc : 0 ≤ C) (hk : 0 ≤ K) : 0 ≤ secondError C K := by
  unfold secondError firstSize firstError
  positivity

lemma size_nonneg (hc : 0 ≤ C) (hk : 0 ≤ K) : 0 ≤ secondSize C K := by
  unfold secondSize
  exact add_nonneg (second_nonneg hc hk) (by positivity)

lemma second_split (R : Gate α d) (U : PairM α (Fin d)) (H : Mat α) (p q : Index d) :
    weight R q (weight R p H) - cubic U p q =
      adM (entry q.2.1 q.2.2 (R.R-1))
        (weight R p H * entry q.1.1 q.1.2 (R.Rᴴ-1)) +
      adM (entry q.2.1 q.2.2 (R.R-1))
        ((weight R p H - quadratic U p) * entry q.1.1 q.1.2 (1 : PairM α (Fin d))) +
      adM (entry q.2.1 q.2.2 (R.R-1-U))
        (quadratic U p * entry q.1.1 q.1.2 (1 : PairM α (Fin d))) := by
  rw [map_sub _ (R.R - 1) U, map_sub _ R.Rᴴ 1,weight,cubic]
  simp only [ad_apply,Matrix.sub_mul,Matrix.mul_sub]
  abel

lemma cubic_scale (A : PairM α (Fin d)) (p q : Index d) (z : ℂ) :
    cubic (z • A) p q = z^3 • cubic A p q := by
  have hs (X Y : Mat α) : adM (z • X) Y = z • adM X Y := by
    rw [ad_apply,ad_apply,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  simp only [cubic,quadratic,map_smul,hs,← smul_neg,Matrix.smul_mul,smul_smul]
  ring_nf

namespace Expansion

variable [Nonempty α] (h : Expansion L ε t C R A)
include h

lemma main_bound (p q : Index d) :
    ‖cubic ((t:ℂ) • A) p q‖ ≤ ε^2 * (2*C^3) * t^3 := by
  have hx := (h.leading q.2.1 q.2.2).acts
    ((h.first p).mul (Entries.one (d:=d) h.width q.1.1 q.1.2).toRegular)
  exact hx.trans_eq (by ring)

variable (hK : 0 ≤ K) (hH : Smooth L ε (H-1) (K*t^2))
include hK hH

lemma second_error (p q : Index d) :
    ‖weight R q (weight R p H) - cubic ((t:ℂ) • A) p q‖ ≤ ε^2 * secondError C K * t^4 := by
  have ho := (Entries.one (d:=d) (L:=L) h.width q.1.1 q.1.2).toRegular
  have hx := (h.shift q.2.1 q.2.2).acts
    ((h.first_bound hK hH p).mul (h.reverse q.1.1 q.1.2).toRegular)
  have hy := (h.shift q.2.1 q.2.2).acts ((h.first_error hH p).mul ho)
  have hz := (h.rest q.2.1 q.2.2).acts ((h.first p).mul ho)
  rw [second_split]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hx hy)) hz).trans_eq ?_)
  unfold secondError
  ring

lemma second_bound (p q : Index d) :
    ‖weight R q (weight R p H)‖ ≤ ε^2 * secondSize C K * t^3 := by
  have hm := h.second_error hK hH p q
  have hh := h.main_bound p q
  have hn := second_nonneg h.nonneg hK
  have ht := h.small
  have hi := mul_nonneg (show 0 ≤ ε^2 * secondError C K * t^3 by positivity)
    (sub_nonneg.mpr h.size)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hm hh).trans ?_)
  unfold secondSize
  linarith

end Expansion

end Kpz.ThermalRegister.Response

