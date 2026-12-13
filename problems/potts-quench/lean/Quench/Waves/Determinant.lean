module

public import Quench.Waves.Labels
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.GroupTheory.Perm.Fin

/-!
# At scattering phase zero the labelled sum is a determinant
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
namespace Packet

variable {D : Packet n} {d t : ℂ}


variable {x : Locations n} {y : Arrows n}

theorem ordered (y : Half n) : ∃ x : Locations n, StrictMono x ∧ Places y.1 x := by
  let s := univ.filter (fun k => bits y.1 k = 1)
  have hs : s.card = n := by
    have hc (k : Fin (2*n)) : (bits y.1 k).val = if bits y.1 k = 1 then 1 else 0 := by
      rcases bit (bits y.1 k) with h|h <;> simp [h,show (1:Bit).val=1 by decide]
    refine Eq.trans ?_ ((sum_bits y.1).trans y.2)
    simp [hc,s]
  refine ⟨s.orderEmbOfFin hs,(s.orderEmbOfFin hs).strictMono,(s.orderEmbOfFin hs).injective,?_⟩
  intro k
  change bits y.val k = 1 ↔ k ∈ Set.range (s.orderEmbOfFin hs)
  rw [range_orderEmbOfFin]
  simp [s]

theorem Places.permute (hx : Places y x) (σ : Equiv.Perm (Fin n)) : Places y (x ∘ σ) := by
  refine ⟨hx.injective.comp σ.injective,fun k => ?_⟩
  rw [hx.occupied]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨σ.symm i,by simp [hi]⟩
  exact fun ⟨j,hj⟩ => ⟨σ j,hj⟩

theorem Places.relabel (hx : Places y x) {x' : Locations n} (hx' : Places y x') :
    ∃ σ : Equiv.Perm (Fin n), x ∘ σ = x' := by
  have he (i : Fin n) : ∃ j, x j = x' i :=
    (hx.occupied _).mp ((hx'.occupied _).mpr ⟨i,rfl⟩)
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    exact hx'.injective ((hf i).symm.trans ((congrArg x hij).trans (hf j)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),funext hf⟩

theorem value_perms (D : Packet n) (hx : Places y x) :
    D.value y = ∑ σ : Equiv.Perm (Fin n), D.point (x ∘ σ) := by
  symm
  unfold value
  apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => x ∘ σ)
  · exact fun σ _ => mem_positions.mpr (hx.permute σ)
  · exact fun σ _ τ _ he => Equiv.ext fun i => hx.injective (congrFun he i)
  · intro x' hx'
    obtain ⟨σ,hσ⟩ := hx.relabel (mem_positions.mp hx')
    exact ⟨σ,mem_univ _,hσ⟩
  · exact fun _ _ => rfl

theorem free_factors (hr : ∀ i j, D.r i j = -1) (hm : StrictMono x)
    (σ : Equiv.Perm (Fin n)) : D.factors (fun i => (x (σ i)).val) = ↑(σ.sign : ℤ) := by
  rw [factors,Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp only [Units.coe_prod,Int.cast_prod]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  change (if x (σ i) < x (σ j) then (1:ℂ) else D.r i j) = _
  simp only [hm.lt_iff_lt,hr]
  split <;> simp

theorem determinant (hr : ∀ i j, D.r i j = -1) (hx : Places y x) (hm : StrictMono x) :
    D.value y = (Matrix.of fun i j => D.a j ^ (x i).val).det := by
  rw [value_perms D hx,Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  simp only [point,term,Function.comp_apply,free_factors hr hm σ,of_apply]

end Packet

end Quench.Bethe
end
