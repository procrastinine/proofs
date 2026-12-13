module

public import Quench.Three.Fusion.Flux

/-!
# A common endpoint formula for both charge sectors

The translation balance of the drive cancels its endpoint product
exactly. The remaining expression is a sum of three dilogarithms,
one quadratic correction and an ordinary integral along a half segment.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

def pair (f : ℂ → ℂ) (t : ℂ) := f (t-1/2) + f (t+1/2)

def sumJ (L : Level n) (t : ℂ) :=
  J (-(drive n t * L.z t)) (pair D.b t) (D.u t + D.a t) +
  J (-L.w t) (pair D.a t) (D.c t) +
  J (-L.z t) (pair D.c t - pair D.b t) (D.a t)

def scalar (L : Level n) (t : ℂ) :=
  D.sumJ L t - res (pair D.a t * D.c t) + res (across t D.flux)

theorem terms (L : Level n) (β : Bulk ell) (ht : t.re = 0) :
    (L.recurrence β).terms t (D.atPoint t) (D.atPoint (t-1/2)) (D.atPoint (t+1/2)) =
    D.sumJ L t := by
  have hx (i : Fin 4) := congrFun (L.recurrence_X β t) i
  have hb := L.BC β (t := t) (by simp [strip,ht])
  have he : (L.recurrence β).active = active := rfl
  have hg : (L.recurrence β).graph = chain := rfl
  rw [Recurrence.terms,he,hg,chain_around,active,sum_insert (by decide),sum_insert (by decide),
    sum_singleton,hx,hx,hx,hb]
  change J _ (pair D.b t) (D.u t+D.a t) + (J _ (pair D.a t) (D.b t+(D.c t-D.b t)) +
    J _ ((D.c (t-1/2)-D.b (t-1/2))+(D.c (t+1/2)-D.b (t+1/2))) (D.a t)) = _
  rw [add_sub_cancel,sub_add_sub_comm,← add_assoc]
  rfl

theorem dot (z w : ℂ) :
    chain.dot (D.atPoint z) (D.atPoint w) =
      D.u z*D.b w + D.b z*D.u w + D.a z*D.c w + D.c z*D.a w := by
  rw [chain_dot]
  change D.u z * D.b w + D.b z * D.u w + D.a z * (D.b w+(D.c w-D.b w)) +
      (D.b z+(D.c z-D.b z))*D.a w = _
  rw [add_sub_cancel,add_sub_cancel]

theorem balance_eq (h : D.u (t-1/2) + D.u (t+1/2) = 0) :
    chain.dot (D.atPoint (t+1/2)) (D.atPoint t) =
      D.boundary t - D.boundary (t-1/2) + pair D.a t * D.c t := by
  rw [D.dot,boundary,boundary,pair,sub_add_cancel]
  linear_combination D.b t * h

variable {D}

theorem Along.value (h : D.Along L β t) (ht : t.re = 0)
    (H : (L.recurrence β).Chart) (hs : halfSegment t ⊆ H.U) :
    H.value t (D.atPoint t) (D.atPoint (t-1/2)) (D.atPoint (t+1/2)) = D.scalar L t := by
  have hi := h.integral ht H hs
  rw [alongAction,alongAction,shifted,shifted,sub_add_cancel] at hi
  have hg : (L.recurrence β).graph = chain := rfl
  have hd : (L.recurrence β).shift = 1/2 := rfl
  rw [Recurrence.Chart.value,D.terms L β ht,hg,hd,D.balance_eq h.balance,
    map_add,map_sub,scalar,← hi]
  abel

theorem Along.equal {s : ℂ} {E : Frame} (h : D.Along L β t) (h' : E.Along L β s)
    (hn : 0 < n) (ht : t.re = 0) (ht' : 0 < t.im)
    (hs : s.re = 0) (hy : t.im ≤ s.im) : D.scalar L t = E.scalar L s := by
  obtain ⟨H,hk,hv⟩ := L.constant β hn ht ht' hs hy (h.logs ht) (h'.logs hs)
  refine (h.value ht H ?_).symm.trans (hv.trans (h'.value hs H ?_))
  · exact fun _ hz => hk ⟨hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.trans hy⟩
  exact fun _ hz => hk ⟨hz.1,hz.2.1,hy.trans hz.2.2.1,hz.2.2.2⟩

end Frame

end Quench.Potts.Three.Spectral
end
