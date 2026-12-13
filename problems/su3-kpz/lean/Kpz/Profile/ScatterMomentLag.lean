import Kpz.Profile.ScatterMomentEdge
import Kpz.Profile.ScatterMomentSkew

/-!
# Current and charge correlations at nonzero separations

To the right of the current insertion, the correlation with a charge cut
decays geometrically from its edge value. Skewness of the time derivative
determines the other half of the sequence.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.LaxChain Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)
  {q : Matrix (Fin d) (Fin d) ℂ}

def rowCurrent (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) :=
  (R.realGate S hS ha.le ha₁ u).Trow (jv q 0) - jv q 0

def rowLag (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℝ) (m : ℤ) :=
  (chi q : ℂ)⁻¹ * ⟪rowCurrent R hS ha₁ ha q u,Sh m (cut R S hS ha₁ ha q v)⟫_ℂ

lemma row_charge (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    (R.realGate S hS ha.le ha₁ u).ChargeGate (R.action q) q
      ((1-1/rowDenom a s u : ℝ) : ℂ) := by
  obtain ⟨y,rfl⟩ := exists_site_charge hS hh ht
  have hk : (2:ℝ)^2 * S.V.cT * S.𝔤.Cadj / 2 = 1 := fixedData_kappa R hS ha.le
  have h := R.realGate_charge S hS ha.le ha₁ u y
  rw [hk] at h
  exact h

lemma row_derivative (hP : S.h = swapM) (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    CutDerivative (swapBond d) (cut R S hS ha₁ ha q u) (rowCurrent R hS ha₁ ha q u) := by
  have h := cut_derivative (swap_conserves q) (realGate_sutherland R hS hP ha.le ha₁ u)
    (row_charge R hS ha₁ ha hh ht u) (R.trace_action_zero ha.le ht)
  rw [jv_swap] at h
  exact h

lemma single_edge (hP : S.h = swapM) (hh : qᴴ = q) (ht : trace q = 0) (v : ℝ) :
    ⟪jv q (-1), cut R S hS ha₁ ha q v⟫_ℂ =
      ((chi q * (2*v/rowDenom a s v^2 * rowVariance d a s) : ℝ) : ℂ) := by
  have hx : tauA (R.action q * R.action q) = ((chi q * rowVariance d a s : ℝ) : ℂ) := by
    rw [←action_norm R ha S.two_le hh ht,normalizedHS_sq,R.action_herm hh]
    exact trace_of_hermitian_pair (R.action_herm hh) (R.action_herm hh)
  rw [← Origin.current_eq hP,Bond.jv,cut,edge_pair,Bond.jcur2_conjTranspose hh,
    real_source R hS ha₁ ha hP hh ht,Matrix.mul_smul,tauA_smul,hx,←Complex.ofReal_mul]
  congr 1
  ring

lemma rowLag_pos (hP : S.h = swapM) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (u v : ℝ) (m : ℕ) :
    rowLag R hS ha₁ ha q u v (m+1) =
      ((1-1/rowDenom a s v : ℝ) : ℂ)^m *
      ((2*v/rowDenom a s v^2 * (rowLoss R hS ha₁ ha q u v - rowVariance d a s) : ℝ) : ℂ) := by
  let G := R.realGate S hS ha.le ha₁ u
  have hj : jv q (-1) ∈ HL (Set.Iic 0) := by
    simpa [jv] using emb_mem_Iic (-1) 2 (jcur q 0 1)
  have he : Sh (-1) (rowCurrent R hS ha₁ ha q u) = G.Trow (jv q (-1)) - jv q (-1) := by
    rw [rowCurrent,map_sub,← Gate.Trow_Sh,Sh_jv,zero_add]
  have hx := (edge_overlaps R hS ha₁ ha hP hh h₀ ht u v).2
  have hχ : (chi q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chi_pos hh h₀).ne'
  rw [rowLag,inner_Sh,neg_add,←Sh_add,he,cut,inner_shift_power
    (row_charge R hS ha₁ ha hh ht v) (Submodule.sub_mem _ (G.Trow_mem_Iic hj) hj)]
  rw [inner_sub_left]
  change _ * (_ * (⟪(R.realGate S hS ha.le ha₁ u).Trow (jv q (-1)),cut R S hS ha₁ ha q v⟫_ℂ -
    ⟪jv q (-1),cut R S hS ha₁ ha q v⟫_ℂ)) = _
  rw [hx,single_edge R hS ha₁ ha hP hh ht]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub]
  field_simp

lemma rowLag_neg (hP : S.h = swapM) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (u v : ℝ) (m : ℕ) :
    rowLag R hS ha₁ ha q u v (-(m+1:ℤ)) =
      ((1-1/rowDenom a s u : ℝ) : ℂ)^m *
      ((-2*u/rowDenom a s u^2 * (rowLoss R hS ha₁ ha q u v - rowVariance d a s) : ℝ) : ℂ) := by
  have h := (row_derivative R hS ha₁ ha hP hh ht u).skew
    ((row_derivative R hS ha₁ ha hP hh ht v).shift (-(m+1:ℤ)))
  have he : rowLag R hS ha₁ ha q u v (-(m+1:ℤ)) =
      -conj (rowLag R hS ha₁ ha q v u (m+1)) := by
    rw [rowLag,rowLag,map_mul,map_inv₀,Complex.conj_ofReal,inner_conj_symm,
      Kpz.Fibre.inner_Sh_left,eq_neg_of_add_eq_zero_left h,mul_neg]
  rw [he,rowLag_pos R hS ha₁ ha hP hh h₀ ht,rowLoss_symm R hS ha₁ ha q v u,
    map_mul,map_pow,Complex.conj_ofReal,Complex.conj_ofReal,
    neg_mul,neg_div,neg_mul,Complex.ofReal_neg,mul_neg]

end Kpz.Profile.Optical
