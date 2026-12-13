import Kpz.Profile.ScatterSites
import Kpz.Profile.ScatterUniversal
import Kpz.Profile.WaveContactEquation
import Kpz.Profile.WaveContactResolvent

/-!
# Exchange estimates for two matrix-valued spins

The exchange on the auxiliary registers also intertwines the matrices
on the product with the physical site. The two scalar-square relations
then reduce the discrepancy estimate to the inverse of the total spin.
-/

noncomputable section

open Matrix Kpz.CurrentBound Kpz.Lax Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Cut.Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {s t : ℝ}


open Scatter

variable {d : ℕ} {U : Matrix ι ι ℂ} {u v : ℝ}
    {X Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}

lemma factor_flatten (X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) (u : ℝ) (z : ℂ) :
    flatten (spectralFactor X u z) = factor (flatten X) u z := by
  rw [spectralFactor,factor,map_add,map_smul,map_smul,map_one]

variable [Nonempty ι] [NeZero d]

lemma exchange_flatten
    (he : ∀ z : ℂ, Intertwines U (spectralFactor X u z * spectralFactor Y v z)
      (spectralFactor Y v z * spectralFactor X u z)) :
    Exchange (flatten X) (flatten Y) (auxHom ι (Fin d) U) u v := by
  intro z
  have h := (he z).flatten_eq
  rw [map_mul,map_mul,factor_flatten,factor_flatten] at h
  exact h

lemma total_bound (hX : TwoPoint X s) (hY : TwoPoint Y t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t)
    (hi : IsUnit (flatten (X + Y))) (hu : Uᴴ*U = 1)
    (he : ∀ z : ℂ, Intertwines U (spectralFactor X u z * spectralFactor Y v z)
      (spectralFactor Y v z * spectralFactor X u z)) :
    let W := auxHom ι (Fin d) U
    normalizedHS (Wᴴ * flatten X * W - flatten Y) ≤
      (s+t)*(t-s+|u-v|)*normalizedHS (Ring.inverse (flatten (X+Y))) := by
  intro W
  have hw : Wᴴ * W = 1 := by rw [show W = _ from rfl,conjTranspose_auxHom,← map_mul,hu,map_one]
  have ha : (flatten X)ᴴ = flatten X := by rw [flatten_adjoint,twoPoint_adjoint hX]
  have hb : (flatten Y)ᴴ = flatten Y := by rw [flatten_adjoint,twoPoint_adjoint hY]
  have hc : flatten X * flatten X = (s:ℂ)^2 • 1 := by
    rw [← map_mul,hX.square,map_smul,map_one]
  have hd : flatten Y * flatten Y = (t:ℂ)^2 • 1 := by
    rw [← map_mul,hY.square,map_smul,map_one]
  rw [map_add] at hi ⊢
  exact inverse_difference (by rw [ha,hc]) (by rw [hb,hd]) hs ht hst
    (by rw [conjTranspose_add,ha,hb]) hi ((exchange_flatten he).equation hw hc hd)

end Kpz.Profile.Cut.Contact
