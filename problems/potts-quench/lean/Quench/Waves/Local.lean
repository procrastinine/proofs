module

public import Quench.Waves.Cut

/-!
# Cancellation of coincident hops and the local hopping equation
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


def atSite (x : Locations n) (f : Fin n → ℂ) (k : Fin (2*n)) : ℂ :=
  ∑ i, if x i = k then f i else 0

/-- Contribution of the right and left free hops along one bond. -/
def free (D : Packet n) (d : ℂ) (x : Locations n) (k l : Fin (2*n)) :=
  D.point x * (atSite x (fun i => d + D.a i) k +
    atSite x (fun i => d + (D.a i)⁻¹) l)

def bond (D : Packet n) (d : ℂ) (y : Arrows n) (k l : Fin (2*n)) :=
  ∑ x ∈ positions y, D.free d x k l

variable {x : Locations n} {y z : Arrows n} {k l : Fin (2*n)}

theorem atSite_label (f : Fin n → ℂ) {i : Fin n} (hi : x i = k)
    (hx : Function.Injective x) : atSite x f k = f i := by
  rw [atSite,← hi]
  simp [hx.eq_iff]

theorem atSite_empty (f : Fin n → ℂ) (hx : Places y x) (hk : bits y k = 0) :
    atSite x f k = 0 := by simp [atSite,no_slot hx hk]

theorem Law.cancel (h : D.Law d t) (hx : Places y x) (hkl : l = finRotate (2*n) k)
    {i j : Fin n} (hi : x i = k) (hj : x j = l) :
    D.free d x k l + D.free d (exchange x k l) k l = 0 := by
  have hij : i ≠ j := by
    intro heq
    rw [heq,hj,hkl] at hi
    exact neighbouring k hi.symm
  have hi' : exchange x k l i = l := by simp [exchange,hi]
  have hj' : exchange x k l j = k := by simp [exchange,hj]
  have ha := exchange_inj hx.injective k l
  rw [free,free,atSite_label _ hi hx.injective,atSite_label _ hj hx.injective,
    atSite_label _ hj' ha,atSite_label _ hi' ha,h.pair hx hkl hi hj]
  field_simp [h.plane i,h.plane j]
  linear_combination (D.point x) * h.contact i j hij

theorem Law.blocked (h : D.Law d t) (hkl : l = finRotate (2*n) k)
    (he : bits y k = bits y l) : D.bond d y k l = 0 := by
  rcases bit (bits y l) with hl|hl
  · apply sum_eq_zero
    intro x hx
    rw [free,atSite_empty _ (mem_positions.mp hx) hl,
      atSite_empty _ (mem_positions.mp hx) (he.trans hl)]
    ring
  have hs := sum_exchange (fun x => D.free d x k l) (same_bits he)
  suffices D.bond d y k l + D.bond d y k l = 0 by
    exact (mul_eq_zero.mp ((two_mul _).trans this)).resolve_left two_ne_zero
  rw [bond]
  nth_rw 2 [← hs]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun x hx => ?_
  have hp := mem_positions.mp hx
  obtain ⟨i,hi⟩ := (hp.occupied k).mp (he.trans hl)
  obtain ⟨j,hj⟩ := (hp.occupied l).mp hl
  exact h.cancel hp hkl hi hj

theorem Law.opened (h : D.Law d t) (hkl : l = finRotate (2*n) k)
    (he : bits y k ≠ bits y l) (hs : ∀ p, bits z p = bits y (Equiv.swap k l p)) :
    D.bond d y k l = d * D.value y + hop t l (bits y l) * D.value z := by
  rw [bond,value,value,← sum_exchange D.point hs,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have hp := mem_positions.mp hx
  rcases bit (bits y l) with hl|hl
  · obtain ⟨i,hi⟩ := (hp.occupied k).mp
      ((bit (bits y k)).resolve_left (by simpa [hl] using he))
    rw [free,atSite_label _ hi hp.injective,atSite_empty _ hp hl,h.right hp hkl hs hl hi]
    ring
  have hk := (bit (bits y k)).resolve_right (by simpa [hl] using he)
  obtain ⟨j,hj⟩ := (hp.occupied l).mp hl
  rw [free,atSite_empty _ hp hk,atSite_label _ hj hp.injective,h.left hp hkl hs hk hj]
  ring

theorem atSite_sum (x : Locations n) (f : Fin n → ℂ) : ∑ k, atSite x f k = ∑ i, f i := by
  rw [show (∑ k, atSite x f k) = ∑ k, ∑ i, if x i = k then f i else 0 by rfl,sum_comm]
  simp

theorem bond_sum (D : Packet n) (d : ℂ) (y : Arrows n) :
    ∑ k, D.bond d y k (finRotate (2*n) k) = D.energy d * D.value y := by
  unfold bond
  rw [sum_comm,value,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [free,← mul_sum,sum_add_distrib,Equiv.sum_comp,atSite_sum]
  simp only [energy,sum_add_distrib,two_mul]
  ring

end Packet

end Quench.Bethe
end
