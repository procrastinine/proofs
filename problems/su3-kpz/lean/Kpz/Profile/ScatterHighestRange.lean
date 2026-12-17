import Kpz.Profile.ScatterLinearEmbedding
import Kpz.Profile.ScatterHighestSpace

/-!
# Recognizing the range of a highest-weight embedding

If a linear functional is nonzero on every nonzero highest vector in
a stable subspace, a nonzero isometric intertwiner into that subspace
is onto. Any missing summand would supply a second highest vector.
-/

noncomputable section
open Matrix

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {Y : Matrix (Fin d) (Fin d) (Matrix κ κ ℂ)}
  {U : Matrix κ ι ℂ} {W : Submodule ℂ (κ → ℂ)}

omit [DecidableEq ι] [DecidableEq κ] in
lemma adjoint_action (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (hu : ∀ i j, U * X i j = Y i j * U) (i j : Fin d) :
    Uᴴ * Y i j = X i j * Uᴴ := by
  have he := congrArg Matrix.conjTranspose (hu j i).symm
  rw [conjTranspose_mul,conjTranspose_mul] at he
  have hx : (X j i)ᴴ = X i j := congrArg (fun A => A i j) hX
  have hy : (Y j i)ᴴ = Y i j := congrArg (fun A => A i j) hY
  rwa [hx,hy] at he

theorem highest_range (hX : Xᴴ = X) (hY : Yᴴ = Y) (hy : Brackets Y Y)
    (hs : Stable W Y) (hu : Uᴴ * U = 1) (he : ∀ i j, U * X i j = Y i j * U)
    (hw : ∀ v, U *ᵥ v ∈ W) {x : ι → ℂ} (hx : x ≠ 0)
    (hk : ∀ i j, j < i → X i j *ᵥ x = 0) (f : (κ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ v ∈ W, v ≠ 0 → (∀ i j, j < i → Y i j *ᵥ v = 0) → f v ≠ 0) :
    ∀ v, (U * Uᴴ) *ᵥ v = v ↔ v ∈ W := by
  have recover (z : ι → ℂ) : Uᴴ *ᵥ U *ᵥ z = z := by rw [mulVec_mulVec,hu,one_mulVec]
  have hu₀ : U *ᵥ x ≠ 0 := fun hz => hx (by rw [← recover x,hz,mulVec_zero])
  have hg (i j : Fin d) (hij : j < i) : Y i j *ᵥ U *ᵥ x = 0 := by
    rw [mulVec_mulVec,← he,← mulVec_mulVec,hk _ _ hij,mulVec_zero]
  have hfx := hf _ (hw x) hu₀ hg
  let K := W ⊓ LinearMap.ker Uᴴ.mulVecLin
  have hK : Stable K Y := by
    intro i j v hv
    refine ⟨hs i j v hv.1,?_⟩
    change Uᴴ *ᵥ Y i j *ᵥ v = 0
    rw [mulVec_mulVec,adjoint_action hX hY he,← mulVec_mulVec,show Uᴴ *ᵥ v = 0 from hv.2,
      mulVec_zero]
  have empty : K = ⊥ := by
    by_contra hn
    obtain ⟨z,hz,hz₀,a,ha⟩ := highest_exists hy hK hn
    let c := f z / f (U *ᵥ x)
    have heq : z - c • U *ᵥ x = 0 := by
      by_contra hne
      apply hf _ (W.sub_mem hz.1 (W.smul_mem c (hw x))) hne
      · intro i j hij
        rw [mulVec_sub,ha.kill i j hij,mulVec_smul,hg i j hij,smul_zero,sub_zero]
      · rw [map_sub,map_smul,smul_eq_mul,show c = f z / f (U *ᵥ x) from rfl,div_mul_cancel₀ _ hfx,sub_self]
    have hh := sub_eq_zero.mp heq
    have hv : Uᴴ *ᵥ z = 0 := hz.2
    rw [hh,mulVec_smul,recover] at hv
    exact hz₀ (hh.trans (by rw [← mulVec_smul,hv,mulVec_zero]))
  intro v
  rw [← mulVec_mulVec]
  refine ⟨fun e => (e ▸ hw (Uᴴ *ᵥ v) : v ∈ W),fun hv => ?_⟩
  have ht : v - U *ᵥ Uᴴ *ᵥ v ∈ K := by
    refine ⟨W.sub_mem hv (hw _),?_⟩
    change Uᴴ *ᵥ (v - U *ᵥ Uᴴ *ᵥ v) = 0
    rw [mulVec_sub,recover,sub_self]
  rw [empty,Submodule.mem_bot] at ht
  exact (sub_eq_zero.mp ht).symm

end Kpz.Profile.Scatter
