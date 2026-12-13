module

public import Quench.Network.Transform

/-!
# Fourier conversion of one transverse field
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

theorem recolour_eq (j : J) (a b : X) :
    recolour j a b = ∑ c, δ (a+Pi.single j c) b := by
  by_cases h : ∀ i, i ≠ j → b i = a i
  · have hh : recolour j a b = 1 :=
      prod_eq_one fun i hi => by rw [h i (mem_erase.mp hi).1,δ_self]
    have he (c : R) : a + Pi.single j c = b ↔ c = b j - a j := by
      constructor
      · intro hs
        have hv := congrFun hs j
        simp only [Pi.add_apply,Pi.single_eq_same] at hv
        exact eq_sub_of_add_eq' hv
      intro hc
      subst c
      funext i
      by_cases hi : i = j
      · subst i
        simp
      simp [Pi.single_eq_of_ne hi,h i hi]
    simp [hh,δ,he]
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  have hh : recolour j a b = 0 := prod_eq_zero (mem_erase.mpr ⟨hi,mem_univ i⟩)
    (by simp [δ,he])
  rw [hh]
  symm
  refine sum_eq_zero fun c _ => ?_
  have hn : a+Pi.single j c ≠ b := by
    intro h
    exact he (by simpa [Pi.single_eq_of_ne hi] using (congrFun h i).symm)
  simp [δ,hn]

theorem recolour_sum (j : J) (a : X) (g : X → ℂ) :
    ∑ b, (recolour j a b : ℂ) * g b = ∑ c, g (a+Pi.single j c) := by
  simp only [recolour_eq,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp [δ,apply_ite Complex.ofReal,ite_mul]

theorem recolour_wave (j : J) (a k : X) :
    ∑ b, (recolour j a b : ℂ) * wave k b =
      (q R : ℂ) * (δ (k j) 0 : ℂ) * wave k a := by
  rw [recolour_sum j a (wave k)]
  simp_rw [sum_right k a, symmetric k (Pi.single _ _),mark]
  rw [← mul_sum,mul_comm]
  simpa only [sub_zero] using congrArg (· * wave k a) (single_orthogonal (k j) 0)

end Quench.FK.Network.Fourier
end
