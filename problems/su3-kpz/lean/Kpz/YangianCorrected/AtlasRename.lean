import Kpz.YangianCorrected.RotorFit

/-!
# Renaming the configurations of a window

An atlas of a window and the matrices that follow a rotor on it do not depend on how the
configurations of the window are named.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Symmetric Strings
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Renaming the rows of a matrix keeps the norm. -/
theorem rename_norm {σ σ' ν : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype ν] [DecidableEq ν] (e : σ' ≃ σ) (A : Matrix σ ν ℂ) :
    ‖A.submatrix e id‖ = ‖A‖ := by
  have h₁ := Matrix.l2_opNorm_conjTranspose_mul_self (A.submatrix e id)
  have h₂ := Matrix.l2_opNorm_conjTranspose_mul_self A
  have h₃ : (A.submatrix e id)ᴴ*A.submatrix e id = Aᴴ*A := by
    rw [conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv Aᴴ A id e id
  rw [h₃,h₂] at h₁
  exact ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h₁).symm

theorem rename_square {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (e : σ' ≃ σ) (A : Mat σ) :
    ‖A.submatrix e e‖ = ‖A‖ := by
  have h₁ : A.submatrix e e = (A.submatrix id e).submatrix e id := rfl
  have h₂ : (A.submatrix id e)ᴴ = Aᴴ.submatrix e id := rfl
  rw [h₁,rename_norm,← Matrix.l2_opNorm_conjTranspose (A.submatrix id e),h₂,rename_norm,Matrix.l2_opNorm_conjTranspose]

variable {ω ω' : Type} [Fintype ω] [DecidableEq ω] [Fintype ω'] [DecidableEq ω'] {S J : Triple (Mat ω)} {S' : Triple (Mat ω')}

omit [DecidableEq ω] in
/-- The chart after a renaming of the configurations. -/
def Spin.Chart.rename (c : Spin.Chart S) (g : ω' ≃ ω) (h : ∀ a, S' a = (S a).submatrix g g) : Spin.Chart S' where
  κ := c.κ
  q := c.q.submatrix g id
  p := c.p.submatrix id g
  source i := by
    rw [h,Matrix.submatrix_mul_equiv,c.source]
    rfl
  target i := by
    rw [h,Matrix.submatrix_mul_equiv,← c.target]
    rfl

def Spin.Atlas.rename (A : Spin.Atlas S) (g : ω' ≃ ω) (h : ∀ a, S' a = (S a).submatrix g g) : Spin.Atlas S' where
  E := A.E
  chart e := (A.chart e).rename g h
  covers := by
    have h₁ (e : A.E) : ((A.chart e).rename g h).q*((A.chart e).rename g h).p = ((A.chart e).q*(A.chart e).p).submatrix g g := rfl
    simp only [h₁]
    have h₂ : ∑ e, ((A.chart e).q*(A.chart e).p).submatrix g g = (∑ e, (A.chart e).q*(A.chart e).p).submatrix g g := by
      ext x y
      simp only [Matrix.sum_apply,Matrix.submatrix_apply]
    rw [h₂,A.covers]
    exact Matrix.submatrix_one _ g.injective

namespace StringAtlas

/-- The atlas after a renaming of the configurations. -/
def rename (W : StringAtlas S J) (g : ω' ≃ ω) (h : ∀ a, S' a = (S a).submatrix g g) : StringAtlas S' (fun a => (J a).submatrix g g) where
  atlas := W.atlas.rename g h
  sites := W.sites
  nodup := W.nodup
  full := W.full
  spin e a := by
    have h₁ := congrArg (fun X => X.submatrix g id) (W.spin e a)
    rw [h]
    refine Eq.trans ?_ h₁
    exact Matrix.submatrix_mul_equiv (S a) (W.atlas.chart e).q g g id
  level e a := by
    have h₁ := congrArg (fun X => X.submatrix g id) (W.level e a)
    refine Eq.trans ?_ h₁
    exact Matrix.submatrix_mul_equiv (J a) (W.atlas.chart e).q g g id

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {K δ C ε : ℝ}

/-- A matrix that follows a rotor still does so after a renaming. -/
theorem Follows.rename {W : StringAtlas S J} {G : Rotor α K δ} {M : PairM α ω} (hM : W.Follows G C ε M) (g : ω' ≃ ω) (h : ∀ a, S' a = (S a).submatrix g g) :
    (W.rename g h).Follows G C ε (M.submatrix (Prod.map id g) (Prod.map id g)) := by
  let f : α × ω' ≃ α × ω := (Equiv.refl α).prodCongr g
  have hf : (Prod.map id g : α × ω' → α × ω) = f := rfl
  refine ⟨?_,fun e => ?_⟩
  · rw [hf,rename_square]
    exact hM.bounded
  · obtain ⟨φ,h₁,h₂⟩ := hM.chart e
    refine ⟨φ,h₁,le_trans (le_of_eq ?_) h₂⟩
    have h₃ : ((1 : Mat α) ⊗ₖ (W.rename g h).q e) = ((1 : Mat α) ⊗ₖ W.q e).submatrix f id := rfl
    have h₄ : M.submatrix f f*((1 : Mat α) ⊗ₖ W.q e).submatrix f id-φ•(((1 : Mat α) ⊗ₖ W.q e).submatrix f id*G.ribbon (W.sites e)) =
        (M*((1 : Mat α) ⊗ₖ W.q e)-φ•(((1 : Mat α) ⊗ₖ W.q e)*G.ribbon (W.sites e))).submatrix f id := by
      rw [Matrix.submatrix_mul_equiv]
      rfl
    rw [hf]
    change ‖M.submatrix f f*((1 : Mat α) ⊗ₖ W.q e).submatrix f id-φ•(((1 : Mat α) ⊗ₖ W.q e).submatrix f id*G.ribbon (W.sites e))‖ = _
    rw [h₄,rename_norm]

end StringAtlas
end Kpz.Yangian.Corrected
