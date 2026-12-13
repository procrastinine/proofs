module

public import Quench.Network.Coordinates
public import Quench.Kubo.Mirror

/-!
# A collective spin at the first level of a possibly disconnected network
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

/-- A spatial operation preserves the Hamiltonian and permutes the sites.
It may depend on the couplings and need not act transitively. -/
def Spatial (P : Network J E) (τ : Equiv.Perm (X)) :=
  (∀ a b, P.H R (τ a) (τ b) = P.H R a b) ∧
    ∃ e : Equiv.Perm J, ∀ a, τ a = a ∘ e

def fixed (P : Network J E) (v : X → ℂ) := ∀ τ, Spatial P τ → v ∘ τ = v

theorem leading_fixed (L : Ω.First σ) (hp : ∀ j, 0 < P.field j)
    {τ : Equiv.Perm (X)} (hτ : Spatial P τ) : L.vector ∘ τ = L.vector := by
  have hh : reindexAlgEquiv ℝ ℝ τ.symm (P.H R) = P.H R := Matrix.ext hτ.1
  have hi (t : ℝ) (a b : X) :
      P.heat R L.level t (τ a) (τ b) = P.heat R L.level t a b := by
    have hr : reindexAlgEquiv ℝ ℝ τ.symm (P.heat R L.level t) = P.heat R L.level t := by
      rw [heat,Kubo.reindex_exp,map_smul,map_sub,map_smul,map_one,hh]
    exact congrFun (congrFun hr a) b
  have hs (a : X) : Ω.magnet σ (τ a) = Ω.magnet σ a := by
    have hm : magnetization σ (τ a) = magnetization σ a := by
      obtain ⟨e,he⟩ := hτ.2
      rw [he]
      exact Equiv.sum_comp e (fun i => σ (a i))
    simp only [Ground.magnet,mulVec_diagonal,hm,show Ω.x (τ a) = Ω.x a from
      congrFun (Ω.symmetric hp τ hτ.1) a]
  have ht (t : ℝ) (a : X) : (P.heat R L.level t *ᵥ Ω.magnet σ) (τ a) =
      (P.heat R L.level t *ᵥ Ω.magnet σ) a := by
    rw [mulVec,dotProduct,← Equiv.sum_comp τ]
    simp only [hi,hs]
    rfl
  funext a
  refine tendsto_nhds_unique (tendsto_pi_nhds.mp L.limit (τ a)) ?_
  exact (tendsto_pi_nhds.mp L.limit a).congr' (Eventually.of_forall fun t => (ht t a).symm)

/-- A bilinear matrix element, so that the spin and the vector in
the second slot have opposite charges. -/
def collective (f : R → ℂ) (v : X → ℂ) := ∑ a, vac Ω a * (∑ i, f (a i)) * v a

theorem collective_re (f : R → ℂ) (x : X → ℝ) :
    (collective Ω f (fun a => (x a:ℂ))).re = Ω.magnet (fun a => (f a).re) ⬝ᵥ x := by
  simp [collective,vac,Ground.magnet,dotProduct,mulVec_diagonal,magnetization,mul_comm]

theorem collective_im (f : R → ℂ) (x : X → ℝ) :
    (collective Ω f (fun a => (x a:ℂ))).im = Ω.magnet (fun a => (f a).im) ⬝ᵥ x := by
  simp [collective,vac,Ground.magnet,dotProduct,mulVec_diagonal,magnetization,mul_comm]

theorem same_level {τ : R → ℝ} (L : Ω.First σ) (K : Ω.First τ) : L.level = K.level :=
  le_antisymm (L.minimal (vector_ne Ω K) K.eigen K.excited)
    (K.minimal (vector_ne Ω L) L.eigen L.excited)

theorem leading_at (L : Ω.First σ) (hp : ∀ j, 0 < P.field j) {τ : R → ℝ}
    (K : Ω.First τ) :
    Eigen P L.level (fun a => (K.vector a:ℂ)) ∧ fixed P (fun a => (K.vector a:ℂ)) := by
  rw [same_level Ω L K]
  exact ⟨complexify K.eigen,fun _ h => funext fun a =>
    congrArg Complex.ofReal (congrFun (leading_fixed Ω K hp h) a)⟩

theorem collective_visible [Nonempty J] (L : Ω.First σ) (hp : ∀ j, 0 < P.field j)
    (hq : 2 ≤ q R) (f : R → ℂ) (hf : ∑ a, f a = 0) (hn : f ≠ 0) :
    ∃ v : X → ℂ, Eigen P L.level v ∧ fixed P v ∧ collective Ω f v ≠ 0 := by
  by_cases hr : (fun a => (f a).re) = 0
  · have hi : (fun a => (f a).im) ≠ 0 := fun h => hn
      (funext fun a => Complex.ext (congrFun hr a) (congrFun h a))
    have hz : ∑ a, (f a).im = 0 := by rw [← Complex.im_sum,hf,Complex.zero_im]
    obtain ⟨K⟩ := Ω.first_exists hp hq hz hi
    refine ⟨_,(leading_at Ω L hp K).1,(leading_at Ω L hp K).2,fun h => K.positive.ne' ?_⟩
    rw [← collective_im,h,Complex.zero_im]
  have hz : ∑ a, (f a).re = 0 := by rw [← Complex.re_sum,hf,Complex.zero_re]
  obtain ⟨K⟩ := Ω.first_exists hp hq hz hr
  refine ⟨_,(leading_at Ω L hp K).1,(leading_at Ω L hp K).2,fun h => K.positive.ne' ?_⟩
  rw [← collective_re,h,Complex.zero_re]

end Quench.FK.Network.Fourier
end
