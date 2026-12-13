module

public import Quench.Network.OpenEnds

/-!
# The two end readings as normalized matrix elements
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Slab

open scoped Classical
open Potts Matrix Filter Topology

variable {J E C : Type*} {n L K m r : ℕ} {d : ℝ}

variable {X : Type*} [Fintype X]

def norm (A : Matrix X X ℝ) := (1 : X → ℝ) ⬝ᵥ (A *ᵥ 1)

def mean (A : Matrix X X ℝ) (f g : X → ℝ) := f ⬝ᵥ (A *ᵥ g) / norm A

def cov (A : Matrix X X ℝ) (f g : X → ℝ) :=
  mean A f g - mean A f 1 * mean A 1 g

theorem mean_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix X X ℝ) (f g : X → ℝ) :
    mean (c • A) f g = mean A f g := by
  simp only [mean,norm,smul_mulVec,dotProduct_smul,smul_eq_mul,mul_div_mul_left _ _ hc]

theorem cov_smul {c : ℝ} (hc : c ≠ 0) (A : Matrix X X ℝ) (f g : X → ℝ) :
    cov (c • A) f g = cov A f g := by simp only [cov,mean_smul hc]

variable {A : Matrix X X ℝ} {M : ℕ → Matrix X X ℝ}

theorem norm_limit (h : Tendsto M atTop (𝓝 A)) :
    Tendsto (fun k => norm (M k)) atTop (𝓝 (norm A)) := by
  refine (show Continuous (norm (X := X)) from ?_).continuousAt.tendsto.comp h
  unfold norm
  fun_prop

theorem mean_limit (h : Tendsto M atTop (𝓝 A)) (hz : norm A ≠ 0) (f g : X → ℝ) :
    Tendsto (fun k => mean (M k) f g) atTop (𝓝 (mean A f g)) := by
  refine Tendsto.div ?_ (norm_limit h) hz
  exact (show Continuous (fun T : Matrix X X ℝ => f ⬝ᵥ (T *ᵥ g)) by fun_prop).continuousAt.tendsto.comp h

theorem cov_limit (h : Tendsto M atTop (𝓝 A)) (hz : norm A ≠ 0) (f g : X → ℝ) :
    Tendsto (fun k => cov (M k) f g) atTop (𝓝 (cov A f g)) :=
  (mean_limit h hz f g).sub ((mean_limit h hz f 1).mul (mean_limit h hz 1 g))

variable (P : Network J E) [Fintype J] [Fintype E] [Fintype C] [DecidableEq C]
    [Nonempty C] [DecidableEq J] (hd : 0 < d)

theorem spin (hn : 0 < n) (f g : (J → C) → ℝ) :
    (model P C hd n).spinMean ⊥ univ (fun c => f (c ∘ left n) * g (c ∘ right n)) =
      mean (P.kernel C d ^ n) f g := by
  have hs : 0 < scale P d n := pow_pos (prod_pos fun j _ => P.jump_pos hd j) _
  rw [Model.spinMean,mean,norm,transfer P hd hn,transfer P hd hn,mul_div_mul_left _ _ hs.ne']
  simp

theorem covariance (hn : 0 < n) (f g : (J → C) → ℝ) :
    (model P C hd n).spinCov ⊥ univ (fun c => f (c ∘ left n)) (fun c => g (c ∘ right n)) =
      cov (P.kernel C d ^ n) f g := by
  rw [Model.spinCov,cov,← spin P hd hn,← spin P hd hn,← spin P hd hn]
  simp

end Quench.FK.Network.Slab
end
