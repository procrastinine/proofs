import Kpz.ThermalRegister.CutProduct

/-!
# Removing the sum of two half spaces on a finite cut box

A finite Hilbert space projection chooses the unique component to
remove. The two terms of that component can be made orthogonal for
the split state by moving their common register mean to one side.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {H X Y : Matrix ι ι ℂ} {β : ℝ}

lemma thermal_pythagoras (h : Hᴴ = H) (ho : gibbs H β (Xᴴ * Y) = 0) :
    thermalNorm H β (X+Y)^2 = thermalNorm H β X^2 + thermalNorm H β Y^2 := by
  have hh := gibbs_star H (Xᴴ * Y) β h
  rw [ho,map_zero,conjTranspose_mul,conjTranspose_conjTranspose] at hh
  rw [thermalNorm_sq _ _ _ h,thermalNorm_sq _ _ _ h,thermalNorm_sq _ _ _ h,
    conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,gibbs_add,
    gibbs_add,gibbs_add,ho,← hh,add_zero,zero_add,Complex.add_re]

lemma thermal_project (P : Submodule ℂ (Matrix ι ι ℂ)) (h : Hᴴ = H) (β : ℝ)
    (X : Matrix ι ι ℂ) :
    ∃ Y ∈ P, thermalNorm H β Y ≤ thermalNorm H β X ∧
      thermalNorm H β (X-Y) ≤ thermalNorm H β X ∧
      ∀ B ∈ P, gibbs H β (Bᴴ * (X-Y)) = 0 := by
  let S := P.map (Weighted.rep H β)
  obtain ⟨Z,⟨Y,hY,rfl⟩,hZ⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K:=S) (Weighted.rep H β X)
  have ho (B) (hB : B ∈ P) : gibbs H β (Bᴴ * (X-Y)) = 0 := by
    have he := hZ (Weighted.rep H β B) (show _ ∈ S from ⟨B,hB,rfl⟩)
    rw [← map_sub] at he
    rw [gibbs_inner H _ _ β h]
    change inner ℂ (Weighted.rep H β B) (Weighted.rep H β (X-Y)) / _ = 0
    rw [he,zero_div]
  have he := thermal_pythagoras h (ho _ hY)
  rw [add_sub_cancel] at he
  refine ⟨Y,hY,?_,?_,ho⟩
  · apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)).mp
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)).mp
    rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)

end

def localHalf (α : Type) [Fintype α] [DecidableEq α] (d : ℕ) (b : Bool) (n r : ℕ) :
    Submodule ℂ (Joint α d (edges n+1)) where
  carrier := {X | Half b (n+2) X ∧ Middle n r X}
  zero_mem' := by
    exact ⟨fun _ _ _ _ => by rw [Matrix.zero_mul,Matrix.mul_zero],
      fun _ _ _ _ _ => by rw [Matrix.zero_mul,Matrix.mul_zero]⟩
  add_mem' := by
    intro X Y hx hy
    exact ⟨fun i hi => (SU α i).comm_add (hx.1 i hi) (hy.1 i hi),
      fun c i hi => (SU α i).comm_add (hx.2 c i hi) (hy.2 c i hi)⟩
  smul_mem' := by
    intro c X hx
    exact ⟨hx.1.smul c,fun b i hi => (SU α i).comm_smul c (hx.2 b i hi)⟩

def localSides (α : Type) [Fintype α] [DecidableEq α] (d n r : ℕ) :=
  localHalf α d false n r ⊔ localHalf α d true n r

variable {r : ℕ} {X : Joint α d (edges n+1)}

lemma localSides_middle (hx : X ∈ localSides α d n r) : Middle n r X := by
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp hx
  exact fun b i hi => (SU α i).comm_add (hA.2 b i hi) (hB.2 b i hi)

variable [NeZero d] [Nonempty α] (η : Bond d) (β : ℝ)

lemma sides_decompose (hx : X ∈ localSides α d n r) :
    ∃ A ∈ localHalf α d false n r, ∃ B ∈ localHalf α d true n r,
      X = A + B ∧ thermalNorm (splitFree η α n) β A ≤ thermalNorm (splitFree η α n) β X ∧
        thermalNorm (splitFree η α n) β B ≤ thermalNorm (splitFree η α n) β X := by
  obtain ⟨U,hU,V,hV,rfl⟩ := Submodule.mem_sup.mp hx
  let M := registerMean η β U
  let Z := auxHom α (Cfg d (edges n+1)) M
  have hz (b) : Z ∈ localHalf α d b n r := ⟨Half.aux _ _ _ _,Middle.aux _ _ _⟩
  have ha := (localHalf α d false n r).sub_mem hU (hz false)
  have hb := (localHalf α d true n r).add_mem hV (hz true)
  have ho : gibbs (splitFree η α n) β ((U-Z)ᴴ * (V+Z)) = 0 := by
    rw [gibbs_halves η β ha.1.star hb.1,registerMean_star,registerMean_sub,
      show registerMean η β Z = M from registerMean_aux _ _ _ _,show registerMean η β U = M from rfl,
      sub_self,conjTranspose_zero,Matrix.zero_mul,ntr_zero]
  have he := thermal_pythagoras (splitFree_herm η n) ho
  have hsum : U+V = U-Z+(V+Z) := by abel
  rw [← hsum] at he
  refine ⟨_,ha,_,hb,hsum,?_,?_⟩
  · apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)).mp
    rw [he]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)).mp
    rw [he]
    exact le_add_of_nonneg_left (sq_nonneg _)

end Auxiliary
end Kpz.ThermalTransport
