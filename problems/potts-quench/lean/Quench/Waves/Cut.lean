module

public import Quench.Waves.Labels

/-!
# Moving the origin past the seam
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


/-- For the incoming bond ending at zero, lift zero to the upper end of the period. -/
def raised (l : Fin (2*n)) (x : Locations n) (i : Fin n) : ℕ :=
  if l.val=0 ∧ x i = l then 2*n else (x i).val

def liftFactor (t : ℂ) (l : Fin (2*n)) (b : Bit) : ℂ :=
  if l.val=0 ∧ b=1 then t else 1

def hop (t : ℂ) (l : Fin (2*n)) (b : Bit) : ℂ :=
  if l.val=0 then (if b=1 then t⁻¹ else t) else 1

variable {x : Locations n} {y z : Arrows n} {k l : Fin (2*n)}

theorem Law.nonzero (h : D.Law d t) (i : Fin n) : t ≠ 0 := by
  rw [← h.around i]
  refine mul_ne_zero (pow_ne_zero _ (h.plane i)) (prod_ne_zero_iff.mpr fun j hj => ?_)
  exact left_ne_zero_of_mul_eq_one (h.reciprocal i j (mem_erase.mp hj).1.symm)

theorem lift_nonzero (ht : t ≠ 0) (l : Fin (2*n)) (b : Bit) : liftFactor t l b ≠ 0 := by
  unfold liftFactor
  split <;> simp [ht]

theorem raised_inj (hx : Function.Injective x) (l : Fin (2*n)) :
    Function.Injective (raised l x) := by
  intro i j he
  apply hx
  unfold raised at he
  split_ifs at he with a b c
  · exact a.2.trans b.2.symm
  · exact absurd he (x j).isLt.ne'
  · exact absurd he (x i).isLt.ne
  exact Fin.ext he

theorem Law.raise (h : D.Law d t) (hx : Places y x) (l : Fin (2*n)) :
    D.term (raised l x) = D.point x * liftFactor t l (bits y l) := by
  by_cases ho : l.val=0 ∧ bits y l=1
  · obtain ⟨i,hi⟩ := (hx.occupied l).mp ho.2
    rw [liftFactor,ite_eq_left ho,point]
    apply h.wrap i
    · simpa [hi] using ho.1
    · simp [raised,ho.1,hi]
    · intro j hj
      simp [raised,show x j ≠ l from fun he => hj (hx.injective (he.trans hi.symm))]
    · exact Fin.val_injective.comp hx.injective
    · exact fun j => (x j).isLt
  have he (i : Fin n) : ¬ (l.val=0 ∧ x i = l) :=
    fun hw => ho ⟨hw.1,(hx.occupied l).mpr ⟨i,hw.2⟩⟩
  rw [liftFactor,ite_eq_right ho,mul_one,point]
  exact congrArg D.term (funext fun i => by simp [raised,he])

theorem raised_adjacent (hkl : l = finRotate (2*n) k)
    {i j : Fin n} {x' : Locations n} (hi : x i = k) (hj : x' j = l) :
    raised l x' j = raised l x i + 1 := by
  have hne : k ≠ l := hkl.symm ▸ neighbouring k
  have hv : l.val = if k.val+1=2*n then 0 else k.val+1 := by rw [hkl,rotate_val]
  simp only [raised,hi,hj,hne,and_false,ite_false,and_true]
  split_ifs at hv ⊢ <;> omega

theorem Law.right (h : D.Law d t) (hx : Places y x)
    (hkl : l = finRotate (2*n) k) (hs : ∀ p, bits z p = bits y (Equiv.swap k l p))
    (hz : bits y l = 0) {i : Fin n} (hi : x i = k) :
    hop t l (bits y l) * D.point (exchange x k l) = D.point x * D.a i := by
  have hj : exchange x k l i = l := by simp [exchange,hi]
  have hq (j : Fin n) (hne : j ≠ i) : raised l (exchange x k l) j = raised l x j := by
    have hk : x j ≠ k := fun he => hne (hx.injective (he.trans hi.symm))
    simp [raised,exchange,Equiv.swap_apply_def,hk,no_slot hx hz j]
  have ha := D.step i (raised_adjacent hkl hi hj) hq
    (raised_inj hx.injective l) (raised_inj (exchange_inj hx.injective k l) l)
  rw [h.raise (hx.exchange hs),h.raise hx,hz,hs,Equiv.swap_apply_right,
    (hx.occupied k).mpr ⟨i,hi⟩] at ha
  rw [mul_comm]
  simpa [liftFactor,hop,hz] using ha

theorem Law.left (h : D.Law d t) (hx : Places y x)
    (hkl : l = finRotate (2*n) k) (hs : ∀ p, bits z p = bits y (Equiv.swap k l p))
    (hz : bits y k = 0) {j : Fin n} (hj : x j = l) :
    hop t l (bits y l) * D.point (exchange x k l) = D.point x * (D.a j)⁻¹ := by
  have hs' (p : Fin (2*n)) : bits y p = bits z (Equiv.swap k l p) := by simp [hs]
  have ha := h.right (hx.exchange hs) hkl hs' (by simpa [hs] using hz)
    (show exchange x k l j = k by simp [exchange,hj])
  rw [exchange_twice,hs,Equiv.swap_apply_right,hz] at ha
  rw [(hx.occupied l).mpr ⟨j,hj⟩]
  by_cases he : l.val=0
  · simp [hop,he] at ha ⊢
    field_simp [h.plane j,h.nonzero j]
    exact ha.symm
  simp [hop,he] at ha ⊢
  field_simp [h.plane j]
  exact ha.symm

theorem Law.pair (h : D.Law d t) (hx : Places y x)
    (hkl : l = finRotate (2*n) k) {i j : Fin n} (hi : x i = k) (hj : x j = l) :
    D.point (exchange x k l) = D.point x * D.r i j * D.a i * (D.a j)⁻¹ := by
  have hk := (hx.occupied k).mpr ⟨i,hi⟩
  have hl := (hx.occupied l).mpr ⟨j,hj⟩
  have hj' : exchange x k l i = x j := by simp [exchange,hi,hj]
  have hi' : exchange x k l j = x i := by simp [exchange,hi,hj]
  have hq (p : Fin n) (hp : p ≠ i) (hp' : p ≠ j) :
      raised l (exchange x k l) p = raised l x p := by
    have h₁ : x p ≠ k := fun he => hp (hx.injective (he.trans hi.symm))
    have h₂ : x p ≠ l := fun he => hp' (hx.injective (he.trans hj.symm))
    simp [raised,exchange,Equiv.swap_apply_def,h₁,h₂]
  have ha := h.interchange i j (raised_adjacent hkl hi hj)
    (by simp [raised,hj']) (by simp [raised,hi']) hq
    (raised_inj hx.injective l) (raised_inj (exchange_inj hx.injective k l) l)
  rw [h.raise (hx.exchange (same_bits (hk.trans hl.symm))),h.raise hx] at ha
  apply mul_right_cancel₀ (lift_nonzero (h.nonzero i) l (bits y l))
  rw [ha]
  ring

end Packet

end Quench.Bethe
end
