import Kpz.ThermalRegister.CurrentApproximation

/-!
# The first weight update

For a tracial starting weight the update starts with a commutator of
two first-order coefficients. Changing the density by a smooth error of
order t² only changes terms of degree at least three. The error estimate
retains one more bounded derivative.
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

def quadratic (A : PairM α (Fin d)) (p : Index d) : Mat α :=
  adM (entry p.2.1 p.2.2 A) (-entry p.1.1 p.1.2 A)

def firstError (C K : ℝ) := (24*K+3)*C^2

def firstSize (C K : ℝ) := firstError C K + C^2

lemma smooth_neg (hx : Smooth L ε X a) : Smooth L ε (-X) a := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using hx.smul (-1)

lemma first_split (R : Gate α d) (U : PairM α (Fin d)) (H : Mat α) (p : Index d) :
    weight R p H - quadratic U p =
      adM (entry p.2.1 p.2.2 (R.R-1))
        ((H-1) * entry p.1.1 p.1.2 R.Rᴴ) +
      adM (entry p.2.1 p.2.2 (R.R-1))
        (entry p.1.1 p.1.2 (R.Rᴴ-1) + entry p.1.1 p.1.2 U) +
      adM (entry p.2.1 p.2.2 (R.R-1-U)) (-entry p.1.1 p.1.2 U) := by
  rw [map_sub _ (R.R - 1) U, map_sub _ R.Rᴴ 1, entry_one]
  simp only [weight,quadratic,ad_apply,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul]
  abel

namespace Expansion

variable (h : Expansion L ε t C R A)
include h

lemma first (p : Index d) :
    Regular L ε (quadratic ((t:ℂ) • A) p) (ε * C^2 * t^2) := by
  rw [show ε * C^2 * t^2 = ε * (C*t) * (C*t) by ring]
  exact (h.leading _ _).acts' (smooth_neg (h.leading _ _).toSmooth)

variable [Nonempty α] (hK : 0 ≤ K) (hH : Smooth L ε (H-1) (K*t^2))
include hH

lemma first_error (p : Index d) :
    Regular L ε (weight R p H - quadratic ((t:ℂ) • A) p) (ε * firstError C K * t^3) := by
  have hx := (h.shift p.2.1 p.2.2).acts' (hH.mul (h.reverse_full p.1.1 p.1.2) h.width)
  have hy := (h.shift p.2.1 p.2.2).acts' (h.reverse_error p.1.1 p.1.2)
  rw [← map_smul] at hy
  have hz := (h.rest p.2.1 p.2.2).acts' (smooth_neg (h.leading p.1.1 p.1.2).toSmooth)
  rw [first_split]
  exact ((hx.add hy).add hz).mono h.width (by unfold firstError; exact le_of_eq (by ring))

include hK in
lemma first_bound (p : Index d) :
    Regular L ε (weight R p H) (ε * firstSize C K * t^2) := by
  have he := (h.first_error hH p).add (h.first p)
  rw [sub_add_cancel] at he
  have ha := h.width
  have hb := h.small
  have hp : 0 ≤ ε * firstError C K * t^2 := by unfold firstError; positivity
  refine he.mono h.width ?_
  unfold firstSize
  linarith [mul_nonneg hp (sub_nonneg.mpr h.size)]

end Expansion

end Kpz.ThermalRegister.Response

