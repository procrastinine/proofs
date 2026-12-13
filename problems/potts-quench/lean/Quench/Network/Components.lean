module

public import Quench.Network.Transform
public import Quench.Potts.RowEvolution

/-!
# Real and imaginary parts of eigenvectors of the Potts generator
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

variable {I : Type*} [Fintype I] {M : Matrix I I ℝ} {e : ℝ}

theorem real_part {v : I → ℂ} (hv : v ≠ 0)
    (hh : M.map Complex.ofReal *ᵥ v = (e:ℂ) • v) :
    ∃ x : I → ℝ, x ≠ 0 ∧ M *ᵥ x = e • x := by
  obtain ⟨hr,hi⟩ := complex_eigen_iff.mp hh
  by_cases h : (fun i => (v i).re) = 0
  · refine ⟨_, ?_, hi⟩
    intro he
    exact hv (funext fun i => Complex.ext (congrFun h i) (congrFun he i))
  exact ⟨_, h, hr⟩

theorem complexify {x : I → ℝ} (h : M *ᵥ x = e • x) :
    M.map Complex.ofReal *ᵥ (fun i => (x i:ℂ)) = (e:ℂ) • (fun i => (x i:ℂ)) := by
  rw [complex_eigen_iff]
  simp only [Complex.ofReal_re,Complex.ofReal_im,h]
  simp [funext_iff,mulVec,dotProduct]

theorem simple_complex {x : I → ℝ}
    (hs : ∀ y : I → ℝ, M *ᵥ y = e • y → ∃ c : ℝ, y = c • x)
    {v : I → ℂ} (hh : M.map Complex.ofReal *ᵥ v = (e:ℂ) • v) :
    ∃ c : ℂ, v = c • fun i => (x i:ℂ) := by
  obtain ⟨hr,hi⟩ := complex_eigen_iff.mp hh
  obtain ⟨a,ha⟩ := hs _ hr
  obtain ⟨b,hb⟩ := hs _ hi
  refine ⟨⟨a,b⟩,?_⟩
  funext i
  apply Complex.ext
  · simpa [Complex.mul_re] using congrFun ha i
  · simpa [Complex.mul_im] using congrFun hb i

theorem change_shift [DecidableEq I] (M : Matrix I I ℝ) (a : ℝ) (v : I → ℂ) :
    (a • (1 : Matrix I I ℝ) - M).map Complex.ofReal *ᵥ v =
      (a:ℂ) • v - M.map Complex.ofReal *ᵥ v := by
  funext i
  simp [mulVec,dotProduct,Matrix.one_apply,apply_ite Complex.ofReal,sub_mul,
    ite_mul,mul_ite,sum_sub_distrib]

variable [Fintype E] (P : Network J E)

theorem raw_iff {v : X → ℂ} :
    (P.raw R).map Complex.ofReal *ᵥ v = (↑(P.shift-e) : ℂ) • v ↔
    (P.H R).map Complex.ofReal *ᵥ v = (e : ℂ) • v := by
  rw [raw_eq,change_shift,Complex.ofReal_sub,sub_smul,sub_right_inj]

end Quench.FK.Network.Fourier
end
