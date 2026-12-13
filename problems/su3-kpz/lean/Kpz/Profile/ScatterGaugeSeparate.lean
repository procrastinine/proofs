import Kpz.Profile.ScatterGaugeContact
import Kpz.Profile.ScatterMomentSplit

/-!
# Displacement and mixed cut covariance

The trace of a transported charge against the other register equals
half the squared change of the first charge. This identity makes the
mixed trace nonnegative even for rows with unequal ranks and widths.
-/

noncomputable section
set_option linter.unusedSectionVars false
open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate Kpz.LaxFamily Kpz.Setting
open scoped Kronecker ComplexConjugate InnerProductSpace

namespace Kpz.Profile.Cut.Contact
open Scatter RectangleModule

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A B U : Matrix ι ι ℂ}

lemma overlap_square (hu : Uᴴ*U=1) (ha : Aᴴ = A) (hb : Bᴴ = B)
    (ht : tauA (A*B) = 0) (h : Uᴴ*A*U + Uᴴ*B*U = A+B) :
    tauA (Uᴴ*A*U*B) = ((normalizedHS (Uᴴ*A*U - A)^2/2:ℝ):ℂ) := by
  have ha' : (Uᴴ*A*U)ᴴ = Uᴴ*A*U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ha,Matrix.mul_assoc]
  have he := conjugate_pair hu A (A+B)
  rw [ha',ha,Matrix.mul_add Uᴴ,Matrix.add_mul, h,Matrix.mul_add,Matrix.mul_add,
    tauA_add,tauA_add,ht,add_zero] at he
  rw [trace_of_hermitian_pair ha' hb,normalizedHS_sub_rev,normalizedHS_sub_sq,
    normalizedHS_conj (mul_eq_one_comm.mp hu),ha',normalizedHS_sq,ha]
  apply congrArg Complex.ofReal
  have he' := congrArg Complex.re he
  rw [Complex.add_re] at he'
  linarith

variable [Nonempty ι] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (W : RectangleModule κ d b t)
  (ha₁ : 1 ≤ a) (ha : a < d) (hb₁ : 1 ≤ b) (hb : b < d)
  {u v : ℝ} {q : Matrix (Fin d) (Fin d) ℂ} {V : unitaryGroup (ι × κ) ℂ}

def changes (R : RectangleModule ι d a s) (V : unitaryGroup (ι × κ) ℂ)
    (q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  normalizedHS (V.valᴴ * auxHom ι κ (R.action q) * V.val - auxHom ι κ (R.action q))^2/2

theorem changes_pair (hh : q.IsHermitian) (ht : trace q = 0)
    (he : (R.evaluation ha.le).Exchanges (W.evaluation hb.le) u v V) :
    ⟪Innovation.cut R S hS ha₁ ha q u,Innovation.cut W S hS hb₁ hb q v⟫_ℂ =
      (changes R V q:ℂ) := by
  have hv : V.valᴴ * V.val = 1 := UnitaryGroup.star_mul_self V
  have hU := rectangle_boundary S hS R ha.le ha₁ u hh ht (auxHom ι κ) conjTranspose_auxHom
  have hV := rectangle_boundary S hS W hb.le hb₁ v hh ht (siteHom ι κ) conjTranspose_siteHom
  have hx :
      auxHom (ι × κ) (Fin d) V.val *
        (extend (Fin d) (auxHom ι κ) (R.realGate S hS ha.le ha₁ u).R *
          extend (Fin d) (siteHom ι κ) (W.realGate S hS hb.le hb₁ v).R) =
        (extend (Fin d) (siteHom ι κ) (W.realGate S hS hb.le hb₁ v).R *
          extend (Fin d) (auxHom ι κ) (R.realGate S hS ha.le ha₁ u).R) *
          auxHom (ι × κ) (Fin d) V.val := by
    rw [extend_real S hS R ha₁ ha,extend_real S hS W hb₁ hb,smul_mul_smul_comm,smul_mul_smul_comm,
      Matrix.mul_smul,Matrix.smul_mul,mul_comm]
    exact congrArg (fun X => _ • X) (exchange_flatten he.2 0)
  have h := hU.mixed hV hv
    (rowLift_commutes (auxHom ι κ) (siteHom ι κ) (fun A B => aux_site_comm A B) _ _)
    (rowLift_commutes (siteHom ι κ) (auxHom ι κ) (fun A B => (aux_site_comm B A).symm) _ _)
    (rowLift_exchange _ _ _ hx)
  refine h.trans (overlap_square hv ?_ ?_ (mixed_zero (R.trace_action_zero ha.le ht) _)
    (transport_total_mixed R W ha.le hb.le he ht))
  · rw [conjTranspose_auxHom,R.action_herm hh]
  · rw [conjTranspose_siteHom,W.action_herm hh]

end Kpz.Profile.Cut.Contact
