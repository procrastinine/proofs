import Kpz.ThermalPressure.KernelRectangle
import Kpz.ThermalPressure.KernelWidth
import Kpz.ThermalPressure.LazyGate
import Kpz.ThermalVertex.AutomaticSpin

/-!
# The adjoint gap of one row at a rectangular site

The matrices of a rectangular register contain the adjoint representation
once. The average of the gate over a physical spin therefore multiplies the
register spin by a number, and the distance of this number from one is at
least the inverse square of the width. The physical site can be any
rectangle, or a cell of such sites.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect
open Kpz.Yangian.Cells Kpz.ThermalVertex
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalPressure.Kernel

section Labels
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d a s : ℕ}

lemma relabel_action (e : ι ≃ κ) (X : Mat ι) (v : ι → ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ e X *ᵥ (v ∘ e.symm) = (X *ᵥ v) ∘ e.symm := by
  funext i
  simp only [Matrix.coe_reindexAlgEquiv,Matrix.reindex_apply,mulVec,dotProduct,
    Matrix.submatrix_apply,Function.comp_apply]
  exact (Equiv.sum_comp e.symm fun j => X (e.symm i) j * v j)

/-- The same rectangle, with its basis labelled by another type. -/
def relabelled (R : RectangleModule ι d a s) (e : ι ≃ κ) : RectangleModule κ d a s where
  X := fun i j => Matrix.reindexAlgEquiv ℂ ℂ e (R.X i j)
  ξ := R.ξ ∘ e.symm
  herm := by
    ext i j x y
    have h := congrFun (congrFun (R.star_entry j i) (e.symm x)) (e.symm y)
    exact h
  bracket i j k l := by
    have h := congrArg (Matrix.reindexAlgEquiv ℂ ℂ e) (R.bracket i j k l)
    rw [map_sub,map_mul,map_mul,map_sub,apply_ite (Matrix.reindexAlgEquiv ℂ ℂ e),
      apply_ite (Matrix.reindexAlgEquiv ℂ ℂ e),map_zero] at h
    exact h
  unit := by
    rw [← R.unit]
    exact Equiv.sum_comp e.symm fun j => star (R.ξ j) * R.ξ j
  hw := by
    refine ⟨fun i hi j => ?_,fun j hj i => ?_⟩
    · rw [relabel_action,R.hw.outside i hi j]; rfl
    · rw [relabel_action,R.hw.inside j hj i]
      split_ifs <;> rfl
  cyclic K hK hs v := by
    let f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) := LinearMap.funLeft ℂ ℂ e.symm
    have h := R.cyclic (K.comap f) hK (fun i j w hw => by
      have := hs i j _ hw
      change Matrix.reindexAlgEquiv ℂ ℂ e (R.X i j) *ᵥ (w ∘ e.symm) ∈ K at this
      rw [relabel_action] at this
      exact this) (v ∘ e)
    change (v ∘ e) ∘ e.symm ∈ K at h
    rwa [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] at h

lemma relabelled_action [NeZero d] (R : RectangleModule ι d a s) (e : ι ≃ κ) (M : Mat (Fin d)) :
    (relabelled R e).action M = Matrix.reindexAlgEquiv ℂ ℂ e (R.action M) := by
  change Scatter.contract M _ = Matrix.reindexAlgEquiv ℂ ℂ e (Scatter.contract M _)
  simp only [Scatter.contract,map_sum,map_smul]
  rfl

end Labels

section
variable {n d a s : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The register of a rectangle contains the adjoint representation once. -/
theorem rectangle_single (R : RectangleModule ι d a s) (ha : a ≤ d) :
    SingleSpin (unitScale (R.aux S hS ha)) := by
  let e := Fintype.equivFin ι
  have : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let φ := Matrix.reindexAlgEquiv ℂ ℂ e
  let R' := relabelled R e
  have hs := (square R' hS ha).singleSpin
  have hb (b : Fin n) : (unitScale (R'.aux S hS ha)).T b = φ ((unitScale (R.aux S hS ha)).T b) := by
    change ((Real.sqrt 2:ℝ):ℂ) • R'.action (S.V.T b) = φ (((Real.sqrt 2:ℝ):ℂ) • R.action (S.V.T b))
    rw [map_smul,relabelled_action]
  have ht (v : Fin n → ℝ) : (unitScale (R'.aux S hS ha)).act v =
      φ ((unitScale (R.aux S hS ha)).act v) := by
    simp only [LaxFamily.Rep.act,map_sum,map_smul,hb]
  intro E hE
  obtain ⟨z,hz⟩ := hs (φ.toLinearMap ∘ₗ E ∘ₗ φ.symm.toLinearMap) (by
    intro b
    apply LinearMap.ext
    intro X
    have h := LinearMap.congr_fun (hE b) (φ.symm X)
    simp only [LinearMap.comp_apply,ad_apply] at h
    simp only [LinearMap.comp_apply,ad_apply,hb]
    change φ (E (φ.symm (φ _ * X - X * φ _))) = φ _ * φ (E (φ.symm X)) - φ (E (φ.symm X)) * φ _
    rw [map_sub,map_mul,map_mul,φ.symm_apply_apply,h,map_sub,map_mul,map_mul])
  refine ⟨z,fun v => φ.injective ?_⟩
  have := hz v
  rw [ht] at this
  simpa using this

variable {p : ℕ} [NeZero p] {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))

lemma register_trace {i : RowIndex d} (R : RectangleModule ι d (i.1.val+1) (i.2+1)) :
    1/(d:ℝ) ≤ (unitScale (R.aux S hS (rank_bound i))).cT := by
  have ha := i.1.isLt
  have h₀ : (unitScale (R.aux S hS (rank_bound i))).cT = traceFactor d (i.1.val+1) (i.2+1) := by
    change Real.sqrt 2^2 * (traceFactor d (i.1.val+1) (i.2+1)/2) = _
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  have h₁ : ((i.1.val:ℝ)+1) + 1 ≤ d := by
    have : i.1.val+1+1 ≤ d := by omega
    exact_mod_cast this
  have h₂ : (0:ℝ) ≤ i.1.val := Nat.cast_nonneg _
  have h₃ : (0:ℝ) ≤ i.2 := Nat.cast_nonneg _
  have h₄ : (0:ℝ) < (d:ℝ)^2-1 := by nlinarith
  rw [h₀,RectangleModule.traceFactor,div_le_div_iff₀ (by linarith) (by positivity)]
  push_cast
  have h₅ : (d:ℝ)-1 ≤ ((i.1.val:ℝ)+1)*(d-((i.1.val:ℝ)+1)) := by nlinarith
  have h₆ : (d:ℝ)+1 ≤ ((i.2:ℝ)+1)*(d+((i.2:ℝ)+1)) := by nlinarith
  have h₇ : ((d:ℝ)-1)*(d+1) ≤ (((i.1.val:ℝ)+1)*(d-((i.1.val:ℝ)+1)))*(((i.2:ℝ)+1)*(d+((i.2:ℝ)+1))) :=
    mul_le_mul h₅ h₆ (by linarith) (by linarith)
  calc
    _ = (((d:ℝ)-1)*(d+1))*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₇ (by linarith)
    _ = _ := by ring

/-- The coupling of a register to the physical spin grows at most linearly in the width. -/
lemma coupling_norm : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (i : RowIndex d) (R : RectangleModule ι d (i.1.val+1) (i.2+1)),
    ‖pairX (unitScale (R.aux S hS (rank_bound i))) (spin hS D)‖ ≤ C * Fusion.width i := by
  refine ⟨∑ b, Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.T b‖ * ‖(spin hS D).T b‖,
    sum_nonneg fun b _ => by unfold Scatter.spinFactor; positivity,?_⟩
  intro ι _ _ _ i R
  rw [pairX,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  have h := register_norm hS R (Pi.single b 1)
  rw [LaxFamily.Rep.act_single,LaxFamily.Rep.act_single] at h
  have he : (unitScale (R.aux S hS (rank_bound i))).T b ⊗ₖ (spin hS D).T b =
      auxHom ι (Fin p) ((unitScale (R.aux S hS (rank_bound i))).T b) *
        siteHom ι (Fin p) ((spin hS D).T b) := by
    rw [auxHom_apply,siteHom_apply,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [he]
  refine (norm_mul_le _ _).trans ?_
  have h₁ : ‖auxHom ι (Fin p) ((unitScale (R.aux S hS (rank_bound i))).T b)‖ ≤
      ‖(unitScale (R.aux S hS (rank_bound i))).T b‖ := NonUnitalStarAlgHom.norm_apply_le
    ({ auxHom ι _ with map_star' := fun X => (conjTranspose_auxHom X).symm } :
      Mat ι →⋆ₐ[ℂ] PairM ι (Fin p)) _
  have h₂ := norm_siteHom ι ((spin hS D).T b)
  calc
    _ ≤ (Real.sqrt 2 * Scatter.spinFactor d * ‖S.V.T b‖ * Fusion.width i) * ‖(spin hS D).T b‖ :=
      mul_le_mul (h₁.trans h) h₂ (norm_nonneg _) (by
        unfold Scatter.spinFactor
        have := (Fusion.width_pos i).le
        positivity)
    _ = _ := by ring

/-- The gap of the average over one cell, uniformly in the row and in the rapidity. -/
theorem row_gap : ∃ K : ℝ, 1 ≤ K ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (i : RowIndex d) (R : RectangleModule ι d (i.1.val+1) (i.2+1)) (u : ℝ) (m : ℕ) [NeZero m],
    HalfLine.AdjointGap (cellGate (rowGate (rectangleRow hS D R) u) m)
      (unitScale (R.aux S hS (rank_bound i))).T (K * (Fusion.width i + |u|)) := by
  let V := spin hS D
  have hv : 0 < V.cT := spin_positive hS D
  obtain ⟨C,hC,hb⟩ := coupling_norm hS D
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hg : 0 < (S.𝔤.scale (Real.sqrt 2) (by positivity)).Cadj := LieAlg.Cadj_pos _
  let κ := (S.𝔤.scale (Real.sqrt 2) (by positivity)).Cadj * V.cT
  have hκ : 0 < κ := mul_pos hg hv
  let K := 1 + (1+C^2)/κ + d*V.cT
  have h₁ : 0 ≤ (1+C^2)/κ := by positivity
  have h₂ : 0 ≤ d*V.cT := by positivity
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨K,hK,fun ι _ _ _ i R u m _ => ?_⟩
  have hw : 1 ≤ Fusion.width i + |u| := by
    have : Fusion.width i = (i.2:ℝ)+1 := rfl
    rw [this]; linarith [abs_nonneg u,Nat.cast_nonneg (α:=ℝ) i.2]
  have hw₀ : 0 ≤ Fusion.width i := (Fusion.width_pos i).le
  have hU : 1 ≤ K * (Fusion.width i + |u|) := one_le_mul_of_one_le_of_one_le hK hw
  refine HalfLine.adjoint_gap_cell (V:=V) (u:=u) m (spin_count hS) (rectangle_single hS R (rank_bound i))
    (register_positive hS R) hv (Channel.gateAt (matches_chart R D hS (rank_bound i) (rank_bound site)) u)
    (zero_le_one.trans hU) ?_ ?_
  · have hx := hb ι i R
    have h₃ : ‖pairX (unitScale (R.aux S hS (rank_bound i))) V‖^2 ≤ C^2*Fusion.width i^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    have h₄ : 1+C^2 ≤ K^2 * κ := by
      have : 1+C^2 ≤ K*κ := by
        rw [← div_le_iff₀ hκ]; unfold K; linarith
      exact this.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) hκ.le)
    calc
      _ ≤ (1+C^2) * (Fusion.width i+|u|)^2 := by
        rw [← sq_abs u]
        refine (add_le_add le_rfl h₃).trans ?_
        have h₅ := mul_nonneg hw₀ (abs_nonneg u)
        have h₆ := mul_nonneg (sq_nonneg C) h₅
        have h₇ := mul_nonneg (sq_nonneg C) (sq_nonneg |u|)
        have h₈ := sq_nonneg (Fusion.width i)
        linarith only [h₅,h₆,h₇,h₈,show (1+C^2)*(Fusion.width i+|u|)^2 =
          |u|^2 + C^2*Fusion.width i^2 + Fusion.width i^2 + 2*(Fusion.width i*|u|) +
          2*(C^2*(Fusion.width i*|u|)) + C^2*|u|^2 by ring]
      _ ≤ (K^2*κ) * (Fusion.width i+|u|)^2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
      _ = _ := by unfold κ; ring
  · have ht := register_trace hS R
    set c := (unitScale (R.aux S hS (rank_bound i))).cT
    have hc : 0 < c := (by positivity : (0:ℝ) < 1/d).trans_le ht
    have h₅ : V.cT ≤ d*V.cT*c := by
      have := mul_le_mul_of_nonneg_left ht (show 0 ≤ d*V.cT by positivity)
      rwa [mul_one_div,mul_div_cancel_left₀ _ hd.ne'] at this
    have h₆ : 1 + d*V.cT ≤ (K*(Fusion.width i+|u|))^2 := by
      have h₇ : 1 + d*V.cT ≤ K := by unfold K; linarith
      have h₈ : K ≤ K*(Fusion.width i+|u|) := le_mul_of_one_le_right (by linarith) hw
      exact (h₇.trans h₈).trans (le_self_pow₀ hU two_ne_zero)
    nlinarith [mul_le_mul_of_nonneg_right h₆ hc.le]

end

end Kpz.ThermalPressure.Kernel
