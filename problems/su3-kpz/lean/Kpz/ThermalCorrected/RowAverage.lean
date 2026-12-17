import Kpz.ThermalCorrected.ChargeBound

/-!
# Averaging over subsets of transported registers

An incoming end interaction is common to all terms of the average.
The outgoing interaction is allowed to split between the two ends,
with separate spins for the registers left behind. Both directions of
momentum use exactly the same matrices and weights.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window Weighted

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}
    {H J : M ι} {a m : ℕ} {ε : ℝ}

/-- The row products are written in one joint matrix algebra. An
interchange that puts the chosen rows last can be included in each
unitary. Only the physical ranges and bounds of the outgoing end
terms need to be uniform in the auxiliary spaces. -/
structure RowAverage (η : Bond d) (q : One d) (B : ℝ) (w r N : ℕ) where
  α : Type
  [fin : Fintype α]
  [deq : DecidableEq α]
  [ne : Nonempty α]
  I : Type
  [indices : Fintype I]
  n : ℕ
  i : ℕ → Fin (edges n)
  p : I → ℝ
  T : M α
  X : Joint α d (edges n+1)
  L : I → M α
  Y : I → Joint α d (edges n+1)
  Z : I → Joint α d (edges n+1)
  U : I → unitary (Joint α d (edges n+1))
  size : edges n+1 ≤ 8*N
  center : CentralBlock i N r
  input : ∀ k : ℝ, View η q B r N k (free η α (edges n)+X) (currentWave α η q i N k)
  left : compatible X q T i N
  right : ∀ j, compatible (Y j + Z j) q (L j) i N
  normalized : ∑ j, p j = 1
  positive : ∀ j, 0 ≤ p j
  small : ∀ j, ‖L j‖ ≤ B*N
  length : w ≤ edges n
  start : ∀ j, InBall (endSite false (edges n)) w (Y j)
  finish : ∀ j, InBall (endSite true (edges n)) w (Z j)
  norm : ∀ j, ‖Y j‖ + ‖Z j‖ ≤ B
  herm : ∀ j, (Y j + Z j)ᴴ = Y j + Z j
  train : ∀ j, ‖(U j : Joint α d (edges n+1)) * (free η α (edges n)+X) -
    (free η α (edges n)+(Y j + Z j)) * U j‖ * (N:ℝ)^4 ≤ 1

attribute [instance] RowAverage.fin RowAverage.deq RowAverage.ne RowAverage.indices

namespace RowAverage

variable {w : ℕ} (P : RowAverage η q B w r N)

def incoming := free η P.α (edges P.n)+P.X

def outgoing (j : P.I) := free η P.α (edges P.n)+(P.Y j + P.Z j)

def wave (k : ℝ) := currentWave P.α η q P.i N k

def spin (j : P.I) (k : ℝ) := carried (P.U j) (chargeWave q P.T P.i N k)
    (chargeWave q (P.L j) P.i N k)

def image (β : ℝ) (j : P.I) (k : ℝ) :=
  conjugate (P.U j)⁻¹ (imagAverage (P.outgoing j) β (P.wave k))

def retained (β k : ℝ) := routeMean P.p (fun j => P.image β j k)

def momenta (k : ℝ) (b : Bool) : ℝ := if b then -k else k

theorem reverse (hq : qᴴ = q) (k : ℝ) (b : Bool) :
    P.wave (momenta k b) = side (P.wave k) b := by
  cases b
  · rfl
  · exact (plane_adjoint _ (index_star _ (density_star η hq) P.i) _ _).symm

def route (hc : η.Conserves q) (hq : qᴴ = q) (k : ℝ) (b : Bool) (j : P.I) :
    Route P.incoming (side (P.wave k) b) where
  K := P.outgoing j
  U := P.U j
  A := chargeWave q P.T P.i N (momenta k b)
  B := chargeWave q (P.L j) P.i N (momenta k b)
  herm := by rw [outgoing,conjTranspose_add,free_herm,P.herm]
  incoming := by rw [← P.reverse hq]; exact P.left.derivative hc _
  outgoing := by rw [← P.reverse hq]; exact (P.right j).derivative hc _

lemma route_image (hc : η.Conserves q) (hq : qᴴ = q) (k : ℝ) (b : Bool) (j : P.I) :
    (P.route hc hq k b j).image β = P.image β j (momenta k b) := by
  simp only [Route.image,image,route,P.reverse hq]

end RowAverage
end Kpz.ThermalTransport.FiniteRow

