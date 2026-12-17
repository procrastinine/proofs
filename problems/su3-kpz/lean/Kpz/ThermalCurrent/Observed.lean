import Kpz.ThermalCurrent.Early
import Kpz.ThermalCurrent.ScalarResponse

/-!
# Quantitative bounds on the physical spin packet and current Fourier transform

The estimates concern the actual cut at nonzero temperature. The
only loss required here is the spin loss in a single tracial vertex,
including its probability in the block law.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalState.Block

variable [NeZero d] [Nonempty α] {η : Bond d} {β : ℝ}
  {R : Gate α d} {Q : Matrix α α ℂ} {v : Fin N → ℝ}

open Filter Topology Kpz.ThermalTransport
open scoped InnerProductSpace

variable {g : GibbsLimit η β} {q : One d} {C : g.PhysicalCut q}

def currentFunctional (g : GibbsLimit η β) (q : One d) (R : Gate α d)
    (Q : Matrix α α ℂ) (L : Law) (k : ℝ) :=
  ((Insertion.current (η.jcur2 q)).kernel η β R Q (g.susceptibility q) L).fourier k

namespace SpinInput

open ScalarBlock

variable (B : SpinInput η V v A R) (hC : Realizes R (A.act v) C)
    (hf : Fresh η β R) (hp : 0 < g.susceptibility q)
    (S : Scale (Z η β)) {w D : ℝ}
    (hg : Gap (law η β S) (through η β R (A.act v)) w D) (hw : 0 < w) (hd : 0 < D)

include B hC hf hp hg hw hd

/-- There is no limit in the size of the packet or in the frequency. -/
theorem observed_packet (k : ℝ) (W : ℕ) :
    ‖g.equilibrium.packet k W C.b‖^2 ≤
      2 * (‖A.act v‖^2 / g.susceptibility q) *
      ((law η β S).widthMoment 1 + D * w * (law η β S).c⁻¹) := by
  let L := law η β S
  let M := Insertion.spin.kernel η β R (A.act v) (g.susceptibility q) L
  obtain ⟨hy,hu⟩ := B.absolute β S hg hw hd
  obtain ⟨he,he'⟩ := Insertion.spin.initial η β R (A.act v) (g.susceptibility q) L
  have hM := Insertion.spin.kernel_bound η β R (A.act v) (g.susceptibility q) L
  refine (M.packet (E := g.equilibrium) (b := C.b) hy he
    (B.spin_lag hC hf hp S) k W).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (add_le_add he' (mul_le_mul hM hu (tsum_nonneg fun _ => norm_nonneg _)
      (Insertion.spin.bound_nonneg _ _))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [← mul_add, Insertion.bound, abs_of_pos hp, sq, mul_assoc 2]
  rfl

theorem observed_current (k : ℝ) :
    Summable (fun m => ⟪g.normalizedCurrent q,g.form.T m C.b⟫_ℂ) ∧
    ‖currentFunctional g q R (A.act v) (law η β S) k
        (∑' j, ph k 1 ^ j • tailSpin η β R (A.act v) j) -
      g.equilibrium.phi (g.normalizedCurrent q) C.b k 0‖ ≤
      ‖η.jcur2 q‖ * vertexCost R (A.act v) / g.susceptibility q * (law η β S).widthMoment 2 := by
  let L := law η β S
  let M := (Insertion.current (η.jcur2 q)).kernel η β R (A.act v) (g.susceptibility q) L
  have hv : 0 ≤ vertexCost R (A.act v) := norm_nonneg _
  have ht : 0 ≤ ‖η.jcur2 q‖ * vertexCost R (A.act v) / |g.susceptibility q| := by positivity
  obtain ⟨he,h₁⟩ := L.early_bound ht
    (fun m a _ h => Insertion.current_early η β R (X := η.jcur2 q) (χ := g.susceptibility q)
      (A.ntr_act v) m a h)
  rw [abs_of_pos hp] at h₁
  obtain ⟨ha,hb⟩ := M.pairing (E := g.equilibrium) (x := g.normalizedCurrent q) (b := C.b)
    (B.absolute β S hg hw hd).1 he (B.current_lag hC hf hp S) k
  exact ⟨ha,hb.trans h₁⟩

end SpinInput
end Kpz.ThermalCurrent
