module

public import Quench.Three.Fusion.Endpoint

/-!
# Representatives of the scalar invariant

In each representative the second dilogarithm is combined with its
quadratic correction. The logarithm of B only contributes through a
product with the small drive logarithm at infinity. At fixed height
its large partner cancels if the first lift is principal.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

def auxiliary (Y c : ℂ) := li Y - log (1-Y)*c

def core (Y Z a c S : ℂ) := auxiliary Y c + li Z + (S-log (1-Z))*a

def leftValue (X Y Z u a c S : ℂ) := li X - log (1-X)*(u+a) + core Y Z a c S

def X (L : Level n) (t : ℂ) := -(drive n t * L.z t)

theorem left (L : Level n) (hx : (X L t).re < 1) (hy : (-L.w t).re < 1)
    (hz : (-L.z t).re < 1) :
    D.scalar L t = res (leftValue (X L t) (-L.w t) (-L.z t) (D.u t) (D.a t) (D.c t)
      (pair D.c t) + pair D.b t * D.u t + across t D.flux) := by
  unfold scalar sumJ
  rw [show -(drive n t * L.z t) = X L t from rfl]
  rw [J_left hx,J_left hy,J_left hz,← map_add,← map_add,← map_sub,← map_add]
  congr 1
  unfold leftValue core auxiliary X
  ring

theorem central (L : Level n) (hx : (X L t).re < 1) (hy : (-L.w t).re < 1)
    (hz : (-L.z t).re < 1) (hb : pair D.b t = log (1-X L t)) :
    D.scalar L t = res (li (X L t) + core (-L.w t) (-L.z t) (D.a t) (D.c t)
      (pair D.c t - pair D.b t) + across t D.flux) := by
  rw [D.left L hx hy hz,hb]
  congr 1
  unfold leftValue core
  ring

variable {D}

theorem Along.lift1 (h : D.Along L β t) (hn : 0 < n) (ht : t.re = 0) :
    exp (pair D.b t) = 1-X L t ∧ exp (D.u t + D.a t) = X L t := by
  have hm := h.logs ht
  have h₀ := h.reads _ (half_sub t (half_mem ht))
  refine ⟨?_,?_⟩
  · have he' : L.B β (t-1/2) * L.B β (t+1/2) = 1+drive n t*L.z t := by
      rw [L.B_shift β ht,L.first_strip hn (by simp [strip,ht]),drive]
    rw [pair,exp_add,X,sub_neg_eq_add,← he']
    exact congrArg₂ (·*·) (hm.plus 1) (hm.minus 1)
  rw [exp_add,h₀.drive.eq,h₀.Z.eq,mul_neg,X]

theorem Along.lift3 (h : D.Along L β t) (ht : t.re = 0) :
    exp (pair D.c t - pair D.b t) = 1-(-L.z t) ∧ exp (D.a t) = -L.z t := by
  have hm := h.logs ht
  have h₀ := h.reads _ (half_sub t (half_mem ht))
  refine ⟨?_,h₀.Z.eq⟩
  rw [pair,pair,← sub_add_sub_comm,exp_add,sub_neg_eq_add,← L.C_shift β (by simp [ht])]
  have hp : exp (D.c (t-1/2)-D.b (t-1/2)) = -L.C β (t-1/2) := hm.plus 3
  have hn : exp (D.c (t+1/2)-D.b (t+1/2)) = -L.C β (t+1/2) := hm.minus 3
  rw [hp,hn,neg_mul_neg]

theorem Along.right (h : D.Along L β t) (hn : 0 < n) (ht : t.re = 0)
    (hx : 0 < (X L t).re) (hy : (-L.w t).re < 1) (hz : 0 < (-L.z t).re)
    (hx' : log (X L t) = D.u t + D.a t) (hz' : log (-L.z t) = D.a t) :
    D.scalar L t = res (2*offset - li (1-X L t) - li (1-(-L.z t)) +
      auxiliary (-L.w t) (D.c t) + pair D.b t * D.u t + pair D.c t * D.a t + across t D.flux) := by
  obtain ⟨hx₁,hx₂⟩ := h.lift1 hn ht
  obtain ⟨hz₁,hz₂⟩ := h.lift3 ht
  unfold scalar sumJ
  rw [show -(drive n t * L.z t) = X L t from rfl]
  rw [J_right hx hx₁ hx₂,J_left hy,J_right hz hz₁ hz₂,hx',hz',
    ← map_add,← map_add,← map_sub,← map_add]
  congr 1
  unfold auxiliary
  ring

end Frame

end Quench.Potts.Three.Spectral
end
