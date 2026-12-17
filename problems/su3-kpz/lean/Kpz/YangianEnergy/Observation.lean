import Kpz.ThermalHierarchy.RingLimit
import Kpz.ThermalTransport.Static

/-!
# Centering the conserved insertion

In a finite spin system the next conserved charge can always be
centered without changing its commutators. The resulting ordinary
product determines the drift derivative before any estimate on
small-field variances.
-/

noncomputable section

open Matrix Kpz.ThermalState

namespace Kpz.ThermalHierarchy.Ring

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H Q X J : Matrix ι ι ℂ}

def observe (β : ℝ) (hh : Hᴴ = H) (hq : Qᴴ = Q) (hx : Xᴴ = X) (hj : Jᴴ = J)
    (hs : Commute H Q) (hc : Commute H X) (hp : Commute Q X) : Ring where
  ι := ι
  H := H
  Q := Q
  J := J
  X := centered H β X
  energy := hh
  charge := hq
  current := hj
  spin := hs
  next := by
    rw [centered, conjTranspose_sub, conjTranspose_smul, Complex.star_def,
      ThermalTransport.gibbs_star _ _ _ hh, hx, conjTranspose_one]
  flow := hc.sub_right ((Commute.one_right _).smul_right _)
  compat := hp.sub_right ((Commute.one_right _).smul_right _)

theorem observe_centered (β : ℝ) (hh : Hᴴ = H) (hq : Qᴴ = Q) (hx : Xᴴ = X) (hj : Jᴴ = J)
    (hs : Commute H Q) (hc : Commute H X) (hp : Commute Q X) :
    let P := observe β hh hq hx hj hs hc hp
    gibbs P.H β P.X = 0 := by
  change gibbs H β (centered H β X) = 0
  rw [centered, gibbs_sub, gibbs_smul, gibbs_one _ _ hh, mul_one, sub_self]

variable (P : Ring) {β : ℝ}

theorem smallFields_of_zero (hq : gibbs P.H β P.Q = 0) (hx : gibbs P.H β P.X = 0)
    (L B : ℝ) : P.SmallFields β L B ↔
      ∀ W ∈ ({P.Q, P.X} : Set (Matrix P.ι P.ι ℂ)),
        ∀ t ∈ Set.Icc (-(Real.sqrt L)⁻¹) (Real.sqrt L)⁻¹,
          |(connected (tilt P.H β W t) 1 W W).re| ≤ B * L := by
  constructor
  · exact fun hf W hw => (hf W hw).2
  intro hf W hw
  refine ⟨?_, hf W hw⟩
  rcases hw with rfl | hW
  · exact hq
  · rw [Set.mem_singleton_iff.mp hW]
    exact hx

theorem derivative_of_zero (hx : gibbs P.H β P.X = 0) (L : ℝ) :
    (-deriv (P.drift β L) 0) = (gibbs P.H β (P.Q * P.X * P.J)).re / L := by
  have he := (tilt_product β P.energy P.next P.flow P.Q P.J P.compat L).deriv
  rw [centered, hx, zero_smul, sub_zero] at he
  unfold drift
  rw [he, neg_div, neg_neg]

end Kpz.ThermalHierarchy.Ring
