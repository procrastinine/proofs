import Kpz.Profile.ScatterMomentReverse
import Kpz.Profile.ScatterMomentSplit
import Kpz.Profile.WaveOriginGate

/-!
# A two-row current overlap at the edge of a cut

The mixed overlap uses precisely the charge lost in one crossing of
the registers. Exchange of the two rows leaves this charge loss invariant.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open Kpz.LaxFamily Kpz.LaxChain
open scoped Kronecker InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Optical
open Scatter Scatter.RectangleModule Cut Cut.Contact Cut.Innovation

variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (R : RectangleModule ι d a s) (hS : IsDefiningSU S) (ha₁ : 1 ≤ a) (ha : a < d)
  {q : Matrix (Fin d) (Fin d) ℂ}

/-- Half the squared distance of two transported charges in units of the site variance. -/
def rowLoss (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℝ) :=
  ‖cut R S hS ha₁ ha q u - cut R S hS ha₁ ha q v‖ ^ 2 / 2 / chi q

lemma rowLoss_symm (q : Matrix (Fin d) (Fin d) ℂ) (u v : ℝ) :
    rowLoss R hS ha₁ ha q u v = rowLoss R hS ha₁ ha q v u := by
  unfold rowLoss
  rw [norm_sub_rev]

include ha in
lemma action_norm (hd : 2 ≤ d) (hh : qᴴ = q) (ht : trace q = 0) :
    normalizedHS (R.action q) ^ 2 = chi q * rowVariance d a s := by
  rw [normalizedHS_sq,R.action_herm hh]
  change (ntr (R.action q * R.action q)).re = _
  rw [R.ntr_action ha.le hd ht,Complex.re_ofReal_mul,chi,rowVariance]
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

include ha₁ ha hS in
lemma real_source (hP : S.h = swapM) (hh : qᴴ = q) (ht : trace q = 0) (u : ℝ) :
    source (R.realGate S hS ha.le ha₁ u) ((bondOf S).jcur2 q) =
      ((2 * u / rowDenom a s u ^ 2 : ℝ) : ℂ) • R.action q := by
  obtain ⟨y,rfl⟩ := exists_site_charge hS hh ht
  let F := fixedData R hS ha.le
  have hF : F.R1 := fixedData_real R hS ha.le ha₁
  have hF' : F.R2 := fixedData_sutherland R hS hP ha.le
  have hc := source_current F hF hF' le_rfl u y
  have hκ : F.κ = 1 := fixedData_kappa R hS ha.le
  rw [hκ,mul_one] at hc
  rw [← R.aux_act S hS ha.le]
  exact hc

theorem edge_overlaps (hP : S.h = swapM) (hh : qᴴ = q) (h₀ : q ≠ 0)
    (ht : trace q = 0) (u v : ℝ) :
    let G := R.realGate S hS ha.le ha₁ u
    let b := cut R S hS ha₁ ha q v
    let L := rowLoss R hS ha₁ ha q u v
    ⟪cut R S hS ha₁ ha q u,b⟫_ℂ = ((chi q * (rowVariance d a s - L) : ℝ) : ℂ) ∧
    ⟪G.Trow (jv q (-1)),b⟫_ℂ = ((chi q * (2 * v / rowDenom a s v ^ 2 * L) : ℝ) : ℂ) := by
  obtain ⟨U,he⟩ := (R.evaluation ha.le).exists_exchange (R.evaluation ha.le) u v
  have hu : U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U
  have hG := rectangle_boundary S hS R ha.le ha₁ u hh ht (auxHom ι ι) conjTranspose_auxHom
  have hH := rectangle_boundary S hS R ha.le ha₁ v hh ht (siteHom ι ι) conjTranspose_siteHom
  have hc : LocalExchange (R.realGate S hS ha.le ha₁ u) (R.realGate S hS ha.le ha₁ v) U.val :=
    mixed_exchange S hS R R ha₁ ha he
  obtain ⟨hp,hj⟩ := register_split (R.action_herm hh) (R.trace_action_zero ha.le ht) hu
    (transport_total R ha.le he ht)
  have hD := cut_exact S hS R R ha₁ ha hh ht he
  rw [← hD,action_norm R ha S.two_le hh ht] at hp
  rw [← hD] at hj
  have hχ := chi_pos hh h₀
  constructor
  · have hx := cut_pair_of_norm hu hc (R.action_herm hh) (cut_norm S hS R ha₁ ha hh ht u)
      (cut_norm S hS R ha₁ ha hh ht v)
    refine hx.trans (hp.trans ?_)
    unfold rowLoss
    congr 1
    field_simp
  · have hx := mixed_edge_pair hG hH hu hc ((bondOf S).jcur2 q)
    rw [Bond.jcur2_conjTranspose hh,real_source R hS ha₁ ha hP hh ht,map_smul,
      Matrix.mul_smul,tauA_smul,hj] at hx
    rw [← Origin.current_eq hP,Bond.jv]
    refine hx.trans ?_
    unfold rowLoss
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp

end Kpz.Profile.Optical
