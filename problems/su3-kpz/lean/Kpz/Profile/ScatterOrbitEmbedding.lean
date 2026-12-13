import Kpz.Profile.ScatterOrbitCoefficients

/-!
# Isometric inclusions of cyclic tensor products

An equality of moments gives an isometry onto the orbit in the second
space. The isometry and its adjoint both intertwine the coefficients,
so removing the image leaves an invariant orthogonal complement.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter.Pencil

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype d] [LinearOrder d]
  {P : Pencil d (Matrix ι ι ℂ)} {Q : Pencil d (Matrix κ κ ℂ)}
  {x : ι → ℂ} {y : κ → ℂ}

structure Embeds (P : Pencil d (Matrix ι ι ℂ)) (Q : Pencil d (Matrix κ κ ℂ))
    (U : Matrix κ ι ℂ) : Prop where
  isometry : Uᴴ * U = 1
  linear : ∀ i j, U * P.S i j = Q.S i j * U
  constant : ∀ i j, U * P.C i j = Q.C i j * U
  linear_adj : ∀ i j, Uᴴ * Q.S i j = P.S i j * Uᴴ
  constant_adj : ∀ i j, Uᴴ * Q.C i j = P.C i j * Uᴴ

lemma common_isometry
    (hg : ∀ p ∈ P.commonOrbit Q x y, ∀ q ∈ P.commonOrbit Q x y,
      star p.1 ⬝ᵥ q.1 = star p.2 ⬝ᵥ q.2)
    (hd : ∀ v, ∃ w, (v,w) ∈ P.commonOrbit Q x y) :
    ∃ U : Matrix κ ι ℂ, Uᴴ * U = 1 ∧ ∀ p ∈ P.commonOrbit Q x y, U *ᵥ p.1 = p.2 := by
  choose f hf using fun i : ι => hd (Pi.single i 1)
  let U : Matrix κ ι ℂ := Matrix.of fun i j => f j i
  have h (p : (ι → ℂ) × (κ → ℂ)) (hp : p ∈ P.commonOrbit Q x y) :
      Uᴴ *ᵥ p.2 = p.1 := by
    funext i
    change star (f i) ⬝ᵥ p.2 = p.1 i
    rw [← hg _ (hf i) p hp]
    simp
  have he : Uᴴ * U = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, mulVec_single_one, one_mulVec]
    exact h _ (hf i)
  refine ⟨U,he,fun p hp => ?_⟩
  have hw : (p.1,U *ᵥ p.1) ∈ P.commonOrbit Q x y := by
    have hs := (P.commonOrbit Q x y).sum_mem (t := univ) fun i _ =>
      (P.commonOrbit Q x y).smul_mem (p.1 i) (hf i)
    convert hs using 1
    apply Prod.ext
    · ext i
      simp [Prod.fst_sum, Pi.single_apply]
    ext i
    simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mulVec, dotProduct, U, Matrix.of_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hs := (P.commonOrbit Q x y).sub_mem hw hp
  have h₀ := (hg _ hs _ hs).symm
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, star_zero, zero_dotProduct] at h₀
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h₀)

lemma embeds_of_common {U : Matrix κ ι ℂ}
    (had : P.ClosedAdjoints Q x y)
    (hd : ∀ v, ∃ w, (v,w) ∈ P.commonOrbit Q x y)
    (hu : Uᴴ * U = 1) (hf : ∀ p ∈ P.commonOrbit Q x y, U *ᵥ p.1 = p.2) :
    P.Embeds Q U := by
  have he (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
      (h : ∀ p ∈ P.commonOrbit Q x y, (A *ᵥ p.1,B *ᵥ p.2) ∈ P.commonOrbit Q x y) :
      U * A = B * U := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨w,hw⟩ := hd (Pi.single i 1)
    have hw' : U *ᵥ Pi.single i 1 = w := hf _ hw
    rw [← mulVec_mulVec, ← mulVec_mulVec, hw']
    exact hf _ (h _ hw)
  have ha (l : Letter d) : Uᴴ * Q.entry l = P.entry l * Uᴴ := by
    have h := congrArg Matrix.conjTranspose (he _ _ (had l))
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose] at h
    exact h.symm
  exact ⟨hu, fun i j => he _ _ (fun _ => common_linear i j),
    fun i j => he _ _ (fun _ => common_constant i j),
    fun i j => ha ⟨.linear,i,j⟩, fun i j => ha ⟨.constant,i,j⟩⟩

lemma embedding_of_moments {W : Submodule ℂ (κ → ℂ)}
    (hy : y ∈ W) (hs : Stable W Q.S) (hc : Stable W Q.C)
    (hm : ∀ w, vectorState x (P.word w) = vectorState y (Q.word w))
    (had : P.ClosedAdjoints Q x y)
    (hd : ∀ v, ∃ w, (v,w) ∈ P.commonOrbit Q x y) :
    ∃ U : Matrix κ ι ℂ, P.Embeds Q U ∧ ∀ v, U *ᵥ v ∈ W := by
  obtain ⟨U,hu,hf⟩ := common_isometry (common_gram hm had) hd
  refine ⟨U, embeds_of_common had hd hu hf, fun v => ?_⟩
  obtain ⟨w,hw⟩ := hd v
  rw [show U *ᵥ v = w from hf _ hw]
  exact common_range hy hs hc hw

end Kpz.Profile.Scatter.Pencil
