import Kpz.Profile.ScatterGaugeAverages
import Kpz.Profile.ScatterGaugeCovariance
import Kpz.Profile.WavePhysicalIsometry

/-!
# Mixing different row labels on the same charge space

Every marked rectangle determines one centred innovation per colour
direction. Averaging separated marks makes the aggregate variance
small, while the component parallel to the site charge is unchanged.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows Kpz.Rows.Gate Kpz.LaxFamily
open Kpz.Fibre Kpz.Setting
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule Optical Innovation

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)

abbrev Mark (d : ℕ) := RowIndex d × ℝ

def markRadius (x : Mark d) := radius (halfWidth (x.1.1.val+1) (x.1.2+1)) x.2

def markVariance (x : Mark d) := rowVariance d (x.1.1.val+1) (x.1.2+1)

def markDenom (x : Mark d) := rowDenom (x.1.1.val+1) (x.1.2+1) x.2

lemma mark_height (x : Mark d) : x.1.1.val+1 < d := by
  have := x.1.1.isLt
  omega

lemma mark_radius_ge (x : Mark d) : 1 ≤ markRadius x :=
  radius_one (rowDenom_ge (Nat.succ_pos _) (Nat.succ_pos _) _)

lemma mark_radius_sq (x : Mark d) : markRadius x ^ 2 = markDenom x := radius_sq _ _

lemma mark_denom_ge (x : Mark d) : 1 ≤ markDenom x :=
  rowDenom_ge (Nat.succ_pos _) (Nat.succ_pos _) _

lemma mark_variance_pos (hd : 2 ≤ d) (x : Mark d) : 0 < markVariance x :=
  rowVariance_pos hd (Nat.succ_pos _) (mark_height _) (Nat.succ_pos _)

def markVector (x : Mark d) (q : Matrix (Fin d) (Fin d) ℂ) :=
  fluctuation hS (exteriorRectangle (row_height x.1) (x.1.2+1))
    (Nat.succ_pos _) (mark_height x) q x.2

def colourVector (x : Mark d) (j : Fin n) := markVector hS x (S.V.T j)

lemma colour_covariance {x y : Mark d} (hz : 6*markRadius x ≤ markRadius y) :
    |covariance (colourVector hS x) (colourVector hS y)| ≤
      6*(markRadius x/markRadius y)*(n*S.V.cT) :=
  separated_gram hS (exteriorRectangle (row_height x.1) (x.1.2+1))
    (exteriorRectangle (row_height y.1) (y.1.2+1)) (Nat.succ_pos _) (mark_height x)
    (Nat.succ_pos _) (Nat.succ_pos _) (mark_height y) (Nat.succ_pos _) hz

lemma colour_variance (x : Mark d) :
    covariance (colourVector hS x) (colourVector hS x) =
      n*S.V.cT*((2*markDenom x-1)/markVariance x-1) := by
  have he (i : Fin n) : ‖colourVector hS x i‖^2 =
      S.V.cT*((2*markDenom x-1)/markVariance x-1) := by
    rw [←(basis_charge S i).1]
    exact fluctuation_variance hS (exteriorRectangle (row_height x.1) (x.1.2+1))
      (Nat.succ_pos _) (mark_height x) (Nat.succ_pos _) (S.V.herm i) (S.V.trace_T i) x.2
  rw [covariance_self]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

lemma markVector_anchored (x : Mark d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hh : qᴴ = q) (ht : trace q = 0) : markVector hS x q ∈ Kf d :=
  fluctuation_anchored hS _ _ _ (Nat.succ_pos _) hh ht _

lemma markVector_normalized (x : Mark d) (q : Matrix (Fin d) (Fin d) ℂ) :
    markVector hS x (normalizedProbe q) =
      (Real.sqrt (chi q) : ℂ)⁻¹ • markVector hS x q := by
  unfold markVector fluctuation vector cut innovation normalizedProbe
  rw [map_smul,bn_smul,map_smul,smul_comm _ ((Real.sqrt (chi q):ℂ)⁻¹),
    smul_comm _ ((Real.sqrt (chi q):ℂ)⁻¹) (Sh _ _),←smul_sub,
    smul_comm _ ((Real.sqrt (chi q):ℂ)⁻¹),qv,qv,loc_smul,emb_smul,←smul_sub]

end Kpz.Profile.Cut.Contact
