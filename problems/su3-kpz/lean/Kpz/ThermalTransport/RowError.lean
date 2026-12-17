import Kpz.ThermalTransport.LocalMatrix

/-!
# A posteriori control of a row and its adjoint

Take two local matrices X and Y on the same interval. Their distance
from satisfying X = T Y on the infinite chain can be bounded on that
interval alone. We keep the register while sweeping X backwards and
measure the difference from Y in the free Gibbs norm. All additional
sites on the left are accounted for by one finite train estimate.
-/

noncomputable section
open Matrix Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Topology InnerProduct

namespace Kpz.ThermalTransport
open Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d r m : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {R : Gate α d}

namespace Auxiliary

theorem box_pad {v : Loc d} (hv : Supported v r) (m : ℕ) :
    toMat (-(↑(m+r):ℤ)) (m+(2*r+1)) (v:Hs d) =
      padL d 0 (m+(2*r+1)) m (2*r+1) (boxMatrix r v) := by
  rw [← Bond.padL_shift 0 (-(↑(m+r):ℤ)),zero_add,padL_apply,
    show -(↑(m+r):ℤ)+(m:ℤ) = -(r:ℤ) by omega]
  change _ = toMat _ _ (emb _ _ (toMat (-(r:ℤ)) (2*r+1) (v:Hs d)))
  rw [emb_eq_of_mem hv]

def backwards (R : Gate α d) {n : ℕ} (A : Obs d n) : Joint α d n :=
  R.Ug * siteHom α _ A * R.Ugᴴ

omit [Nonempty α] [NeZero d] in
theorem conjugate_backwards (R : Gate α d) {n : ℕ} (A : Obs d n) :
    R.Ugᴴ * backwards R A * R.Ug = siteHom α _ A := by
  rw [backwards,← Matrix.mul_assoc,← Matrix.mul_assoc,R.Ug_unitary.1,Matrix.one_mul,
    Matrix.mul_assoc,R.Ug_unitary.1,Matrix.mul_one]

theorem finite_compare (R : Gate α d) (m : ℕ) (X Y : Obs d (2*r+1)) :
    let X' := padL d 0 (m+(2*r+1)) m (2*r+1) X
    let Y' := padL d 0 (m+(2*r+1)) m (2*r+1) Y
    X' - R.TcU Y' =
      ptrA (R.Ugᴴ * pad (m+(2*r+1)) m (backwards R X - siteHom α _ Y) * R.Ug) := by
  have he : R.Ugᴴ * pad (m+(2*r+1)) m (backwards R X) * R.Ug =
      siteHom α _ (padL d 0 (m+(2*r+1)) m (2*r+1) X) := by
    have h := extendLeft_full (n := m+(2*r+1)) (k := m) R (backwards R X) le_rfl
    rw [conjugate_backwards,extendLeft_site,R.Uk_eq_Ug] at h
    exact h.symm
  dsimp only
  rw [map_sub,Matrix.mul_sub,Matrix.sub_mul,he,pad_site,← ptrAL_apply,map_sub,
    ptrAL_apply,Gate.ptrA_siteHomG,ptrAL_apply,Gate.TcU]

end Auxiliary

namespace GibbsLimit
variable (G : GibbsLimit η β)

theorem truncated_difference {v w : Loc d} (hv : Supported v r) (hw : Supported w r)
    (R : Gate α d) (m : ℕ) :
    truncBox 0 (m+r) ((v:Hs d) - R.Trow w) =
      ⟨emb (-(↑(m+r):ℤ)) (m+(2*r+1))
        (ptrA (R.Ugᴴ * pad (m+(2*r+1)) m
          (backwards R (boxMatrix r v) - siteHom α _ (boxMatrix r w)) * R.Ug)),
        emb_mem_Loc _ _ _⟩ := by
  have hv' : (v:Hs d) ∈ HL (Set.Iic (r:ℤ)) :=
    HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr (by push_cast; omega))) hv
  have hw' : (w:Hs d) ∈ HL (Set.Iic (r:ℤ)) :=
    HL_mono ((Iv_subset_Iic _ _).trans (Set.Iic_subset_Iic.mpr (by push_cast; omega))) hw
  unfold truncBox
  rw [zero_sub,truncate_left (Submodule.sub_mem _ hv' (R.Trow_mem_Iic hw'))
    (L' := m+(2*r+1)) (by push_cast; omega) (by push_cast; omega)]
  apply Subtype.ext
  change EL (Iv _ _) (_ - _) = emb _ _ _
  rw [map_sub,R.EL_Trow (HL_mono (Set.Iic_subset_Iic.mpr (by push_cast; omega)) hw'),
    ← emb_toMat,← emb_sub,box_pad hv,box_pad hw,finite_compare]

namespace Row
variable {G} (A : G.Row R) (T : Train η R)

theorem compare {v w : Loc d} (hv : Supported v r) (hw : Supported w r) :
    ‖G.form.embed v - A.op (G.form.embed w)‖ ≤
      correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*T.B) *
        thermal η β (backwards R (boxMatrix r v) - siteHom α _ (boxMatrix r w)) := by
  have h := ((G.projects_embed v).sub (A.project w) 0).comp (tendsto_add_atTop_nat r)
  apply le_of_tendsto h.norm
  filter_upwards with m
  dsimp only [Function.comp_apply]
  rw [truncated_difference hv hw]
  let M := backwards R (boxMatrix r v) - siteHom α _ (boxMatrix r w)
  let Z := R.Ugᴴ * pad (m+2*r+1) m M * R.Ug
  change ‖G.form.embed ⟨emb (-(↑(m+r):ℤ)) (m+2*r+1) (ptrA Z),emb_mem_Loc _ _ _⟩‖ ≤ _
  rw [G.norm_translated_interior]
  have h₁ := (deviation_le _ β (ptrA Z) (η.HZ_conjTranspose 0 (m+2*r+1))).trans
    (thermal_ptr η β Z)
  have h₂ := (T.cost β (pad (m+2*r+1) m M)).trans
    (mul_le_mul_of_nonneg_left (thermal_pad η β (n := m+2*r) (o := m) le_rfl M) (Real.exp_pos _).le)
  refine (G.interior_le _).trans ((mul_le_mul_of_nonneg_left (h₁.trans h₂)
    (by positivity)).trans_eq ?_)
  unfold M
  ring

theorem adjoint_error (hi : ∀ x, ‖A.op x‖ = ‖x‖) {v : Loc d} (hv : Supported v r) :
    ‖(A.op†) (G.form.embed v) - G.form.embed (finiteReverse R v r)‖ ≤
      correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*T.B) *
        thermal η β (residual (backwards R (boxMatrix r v))) := by
  have he : (A.op†) (A.op (G.form.embed (finiteReverse R v r))) =
      G.form.embed (finiteReverse R v r) :=
    DFunLike.congr_fun ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 hi) _
  have hc := A.compare T hv (finiteReverse_test R (show Test r ‖boxMatrix r v‖ v from
    ⟨hv,le_rfl⟩)).support
  unfold finiteReverse at hc
  rw [boxMatrix_vector] at hc
  rw [← he,← map_sub]
  exact (norm_apply_le_of_norm_le_one (A.op†)
    (by rw [ContinuousLinearMap.adjoint.norm_map]; exact A.contraction) _).trans hc

end Row
end GibbsLimit
end Kpz.ThermalTransport
