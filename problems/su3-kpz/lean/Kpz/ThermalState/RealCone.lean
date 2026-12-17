import Kpz.ThermalState.RealLayers
import Kpz.ThermalState.Restricted

/-!
# Real-time truncation for open chains

Truncating to a neighbourhood of the support incurs an operator
norm error independent of the sizes of the initial support and of
the chain. The two ends of the neighbourhood grow together.
-/

noncomputable section

open Matrix Finset Kpz.Singlet Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalState

variable {d n w r : ℕ} {t K : ℝ}

theorem Avoid.evo {P : Fin n → Prop} {H X : Obs d n} (h : Avoid P H) (hx : Avoid P X)
    (t : ℝ) : Avoid P (Kpz.Singlet.evo H t X) := by
  rw [← evo_imaginary]
  exact (h.smul _).evolved hx t

abbrev SupportedAt (i : Fin (n+1)) (w : ℕ) (A : Obs d (n+1)) :=
  Avoid (fun j => w < (offset i j).natAbs) A

variable {i : Fin (n+1)} {A : Obs d (n+1)}

namespace SupportedAt

theorem before (h : SupportedAt i w A) : Before (i.val+w+1) A :=
  h.mono (by intro j hj; simp only [offset]; omega)

theorem after (h : SupportedAt i w A) : After (i.val-w) A :=
  h.mono (by intro j hj; simp only [offset]; omega)

theorem widen (h : SupportedAt i w A) (hr : w ≤ r) : SupportedAt i r A :=
  h.mono fun _ hj => hr.trans_lt hj

variable [NeZero d] {η : Bond d}

theorem evolved (h : SupportedAt i w A) (η : Bond d) (hr : w ≤ r) (t : ℝ) :
    SupportedAt i r (evo (nearH η i r) t A) :=
  Avoid.evo (P:=fun j => r < (offset i j).natAbs) (fun _ hj => nearH_away η i hj)
    (h.widen hr) t

theorem layers (h : SupportedAt i w A) (hK : 4 * ‖η.h‖ ≤ K) :
    Layers (fun j => nearH η i (w+j)) A K where
  step j := by
    rw [← Nat.add_assoc, norm_sub_rev]
    linarith [norm_nearH_step η i (w+j)]
  outer j := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact shell_commutes η i (w+j) (h.widen (by omega))
  inner j := by
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact (shell_commutes η i (w+j) (fun _ hj => nearH_away η i hj)).symm

theorem truncate (h : SupportedAt i w A) (hk : 0 < K) (hK : 4 * ‖η.h‖ ≤ K)
    (hr : w+r ≤ n) (ht : 0 ≤ t) :
    ‖evo (bondEnergy η (univ : Finset (Fin n))) t A -
      evo (nearH η i (w+r)) t A‖ ≤ ‖A‖ * (1/2:ℝ)^r * Real.exp (2*K*t) := by
  have he : nearH η i (w+(n-w)) = bondEnergy η (univ : Finset (Fin n)) := by
    rw [Nat.add_sub_of_le (by omega : w ≤ n), nearH_full, HZ_bonds, bondEnergy]
  rw [← he]
  exact (h.layers hK).real_tail (fun _ => bondEnergy_herm η _) hk
    (show r ≤ n-w by omega) ht

end SupportedAt

end Kpz.ThermalState
