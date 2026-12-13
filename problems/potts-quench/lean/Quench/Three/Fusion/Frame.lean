module

public import Quench.Three.Fusion.Chart
public import Quench.Three.Contour.Lifts

/-!
# Logarithms on a short segment without zeros

For evaluation choose logarithms u, b, a, c of the drive, B, −Z and
−W, respectively. The chain logarithms are u, b, a and c−b since
W = BC. All choices can vary with the ring and the height.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

structure Frame where
  u : ℂ → ℂ
  b : ℂ → ℂ
  a : ℂ → ℂ
  c : ℂ → ℂ

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

def coord : Fin 4 → ℂ → ℂ := ![D.u,D.b,D.a,fun w => D.c w-D.b w]

def atPoint (z : ℂ) (i : Fin 4) := D.coord i z

def shifted (z : ℂ) := D.atPoint (z+1/2)

structure Reads (L : Level n) (β : Bulk ell) (z : ℂ) : Prop where
  drive : LogAt (drive n) D.u z
  B : LogAt (L.B β) D.b z
  Z : LogAt (fun w => -L.z w) D.a z
  W : LogAt (fun w => -L.w w) D.c z

structure Along (L : Level n) (β : Bulk ell) (t : ℂ) : Prop where
  reads : ∀ z ∈ fullSegment t, D.Reads L β z
  balance : D.u (t-1/2) + D.u (t+1/2) = 0

variable {D}

theorem Reads.nearby (h : D.Reads L β z) : ∀ᶠ w in 𝓝 z, D.Reads L β w := by
  filter_upwards [h.drive.nearby,h.B.nearby,h.Z.nearby,h.W.nearby] with w hu hb ha hc
  exact ⟨hu,hb,ha,hc⟩

theorem Reads.fourth (h : D.Reads L β z) (hz : z ∈ strip) :
    LogAt (fun w => -L.C β w) (fun w => D.c w - D.b w) z := by
  refine (h.W.sub h.B).congr ?_
  filter_upwards [h.B.lifts,L.BC_germ β hz] with w he hw
  have hn : L.B β w ≠ 0 := he ▸ exp_ne_zero _
  change -L.w w / L.B β w = -L.C β w
  rw [← hw,neg_div,mul_div_cancel_left₀ _ hn]

theorem Reads.coord (h : D.Reads L β z) (hz : z ∈ strip) (i : Fin 4) :
    LogAt (L.field β i) (D.coord i) z := by
  fin_cases i
  · exact h.drive
  · exact h.B
  · exact h.Z
  · exact h.fourth hz

theorem in_strip (h : z ∈ fullSegment t) : z ∈ strip := abs_le.mpr ⟨h.1,h.2.1⟩

theorem Along.coords (h : D.Along L β t) (hz : z ∈ fullSegment t) (i : Fin 4) :
    LogAt (L.field β i) (D.coord i) z :=
  (h.reads z hz).coord (in_strip hz) i

theorem Along.logs (h : D.Along L β t) (ht : t.re = 0) :
    (L.recurrence β).Logs t (D.atPoint t) (D.atPoint (t-1/2)) (D.atPoint (t+1/2)) := by
  refine ⟨fun i => (h.coords (half_sub t (half_mem ht)) i).eq,
    fun i => (h.coords (half_sub t (half_start ht)) i).eq,
    fun i => (h.coords (half_shift (half_mem ht)) i).eq,?_⟩
  intro i hi
  have he : i = 0 := by fin_cases i <;> simp [Level.recurrence,active] at *
  subst i
  exact h.balance

end Frame

end Quench.Potts.Three.Spectral
end
