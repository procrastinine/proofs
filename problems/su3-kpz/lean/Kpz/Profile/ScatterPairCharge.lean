import Kpz.Profile.ScatterFusionSimilarity
import Kpz.Profile.ScatterFluctuation
import Kpz.Profile.LimitProjection

/-!
# Charge conservation at all shifts of the paired gate

The sum and difference of the spins transform covariantly under the
diagonal action. The explicit formula therefore conserves the total
charge on the pair and site, including at the fusion endpoint.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Rows.Gate Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {d a s : ℕ} [NeZero d]

lemma product_bracket_left {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
    (hx : Brackets X X) (hi : Independent X Y) : Brackets (X+Y) X := by
  intro i j k l
  rw [Matrix.add_apply, Matrix.add_mul, Matrix.mul_add, (hi k l i j).eq,
    add_sub_add_right_eq_sub, hx]

lemma fusionGate_commutes {Z Y M : Matrix ι ι ℂ}
    (hz : Commute M Z) (hy : Commute M Y) (r u t : ℝ) :
    Commute M (fusionGate Z Y r u t) := by
  have h₁ : Commute M (fusionEven Z r u t) :=
    ((Commute.one_right _).smul_right _).sub_right ((hz.mul_right hz).smul_right _)
  have h₂ : Commute M (fusionEdge Z Y t) := (hz.symm.cfc_real (edgeFactor t)).symm.mul_right hy
  exact (h₁.add_right ((hz.smul_right _).add_right (h₂.smul_right _))).smul_right _

namespace RectangleModule

variable (R : RectangleModule ι d a s) {q : Matrix (Fin d) (Fin d) ℂ}

def pairCharge (q : Matrix (Fin d) (Fin d) ℂ) :=
  auxHom ι ι (R.action q) + siteHom ι ι (R.action q)

lemma pairCharge_trace (ha : a ≤ d) (ht : trace q = 0) :
    trace (R.pairCharge q) = 0 := by
  rw [pairCharge, trace_add, trace_auxHom, trace_siteHom, R.trace_action_zero ha ht,
    mul_zero, add_zero]

lemma pairCharge_adjoint (hh : qᴴ = q) : (R.pairCharge q)ᴴ = R.pairCharge q := by
  rw [pairCharge, conjTranspose_add, conjTranspose_auxHom, conjTranspose_siteHom,
    R.action_herm hh]

lemma pairCharge_square (ha : a ≤ d) (ht : trace q = 0) :
    tauA (R.pairCharge q * R.pairCharge q) = 2 * tauA (R.action q * R.action q) := by
  have he : tauA (auxHom ι ι (R.action q) * siteHom ι ι (R.action q)) = 0 := by
    rw [tauA, auxHom_apply, siteHom_apply, ← mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, trace_kronecker, R.trace_action_zero ha ht, mul_zero, mul_zero]
  rw [pairCharge, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, tauA_add, tauA_add,
    tauA_add, ← aux_site_comm (R.action q) (R.action q), he, ← map_mul (auxHom ι ι),
    ← map_mul (siteHom ι ι),
    Cut.trace_auxiliary, Cut.trace_site, zero_add, add_zero, two_mul]

lemma diagonal_conservation (i j : Fin d) (u t : ℝ) :
    Commute (totalAction R.pairAction i j) (R.pairedGate u t) := by
  have h : Independent ((auxHom ι ι).mapMatrix R.X) ((siteHom ι ι).mapMatrix R.X) :=
    fun p q k l => aux_site_comm (R.X p q) (R.X k l)
  have h₁ : Brackets R.pairAction ((auxHom ι ι).mapMatrix R.X) :=
    product_bracket_left (R.bracket.extend (auxHom ι ι)) h
  have h₂ : Brackets R.pairAction ((siteHom ι ι).mapMatrix R.X) := by
    rw [pairAction, diagonalAction, add_comm]
    exact product_bracket_left (R.bracket.extend (siteHom ι ι)) h.symm
  have hc : Commute (totalAction R.pairAction i j) (flatten R.pairA) := by
    rw [pairA, centered, map_sub, map_smul, map_one, map_sub, map_smul, map_one]
    exact (total_commute h₁ i j).sub_right ((Commute.one_right _).smul_right _)
  have hd : Commute (totalAction R.pairAction i j) (flatten R.pairB) := by
    rw [pairB, centered, map_sub, map_smul, map_one, map_sub, map_smul, map_one]
    exact (total_commute h₂ i j).sub_right ((Commute.one_right _).smul_right _)
  rw [pairedGate, totalSpin, relativeSpin, pairZ, pairY, map_add, map_sub]
  exact fusionGate_commutes (hc.add_right hd) (hc.sub_right hd) _ _ _

theorem pairCharge_commute (q : Matrix (Fin d) (Fin d) ℂ) (u t : ℝ) :
    Commute (R.pairedGate u t) (auxHom (ι × ι) (Fin d) (R.pairCharge q) +
      siteHom (ι × ι) (Fin d) q) := by
  unfold pairCharge
  induction q using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hm hn =>
    rw [map_add R.action, map_add (auxHom ι ι), map_add (siteHom ι ι),
      add_add_add_comm (auxHom ι ι _), map_add, map_add (siteHom (ι × ι) (Fin d)),
      add_add_add_comm]
    exact hm.add_right hn
  | h_std_basis i j c =>
    have he : Matrix.single i j c = c • Matrix.single i j (1:ℂ) := by simp
    rw [R.action_single, map_smul, map_smul, ← smul_add, map_smul, he, map_smul, ← smul_add]
    exact (R.diagonal_conservation j i u t).symm.smul_right _

end RectangleModule

end Kpz.Profile.Scatter
