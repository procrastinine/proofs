import Kpz.ThermalCorrected.ChargeLeg

/-!
# Reading the low-momentum response of one row

For the incoming boundary, use the physical spin to the left
of the measured bond plus the register spin. The outgoing
boundary uses only the physical spin. The wave made from their
difference is the same transported spin as in the single-cut
response.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Weighted Kpz.ThermalCurrent Kpz.Yangian.Corrected.Window

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : One d}

structure SingleRow (η : Bond d) (q : One d) (B k : ℝ) (s r N : ℕ) where
  α : Type
  [fin : Fintype α]
  [deq : DecidableEq α]
  [ne : Nonempty α]
  n : ℕ
  i : ℕ → Fin (edges n)
  T : M α
  X : Joint α d (edges n+1)
  Y : Joint α d (edges n+1)
  U : unitary (Joint α d (edges n+1))
  size : edges n+1 ≤ 8*N
  input : View η q B r N k (free η α (edges n)+X) (currentWave α η q i N k)
  output : View η q B r N k (free η α (edges n)+Y) (currentWave α η q i N k)
  left : compatible X q T i N
  right : compatible Y q 0 i N
  train : ‖(U : Joint α d (edges n+1)) * (free η α (edges n)+X) -
    (free η α (edges n)+Y) * U‖ * (s:ℝ)^40 ≤ 1

attribute [instance] SingleRow.fin SingleRow.deq SingleRow.ne

namespace SingleRow

variable {s : ℕ} {k A : ℝ} (R : SingleRow η q B k s r N)

def spin := carried R.U (chargeWave q R.T R.i N k) (chargeWave q 0 R.i N k)

def pair (β : ℝ) := symPair (free η R.α (edges R.n)+R.X) β
  (currentWave R.α η q R.i N k) R.spin / N

def sizeSq (β : ℝ) := (symPair (free η R.α (edges R.n)+R.X) β R.spin R.spin).re / N

theorem large (hc : η.Conserves q) (hN : 0 < N) (hC : 0 < C)
    (hb : R.sizeSq β ≤ (C*(s:ℝ)^2)^2) (ho : A*s ≤ |(R.pair β).re|) :
    LargeWave η q β B (max C (8*‖q‖)) A k s r N := by
  have hn : 0 < (N:ℝ) := by positivity
  refine ⟨R.α × Cfg d (edges R.n+1),inferInstance,inferInstance,inferInstance,_,_,_,
    chargeWave q R.T R.i N k,chargeWave q 0 R.i N k,R.U,R.input,R.output,
    R.left.derivative hc k,R.right.derivative hc k,?_,R.train,?_,?_⟩
  · refine (outgoing_norm ..).trans ?_
    have hn' : (↑(edges R.n + 1) : ℝ) ≤ 8*N := by exact_mod_cast R.size
    calc
      _ ≤ N*(‖q‖*(8*(N:ℝ))) := by gcongr
      _ = 8*‖q‖*(N:ℝ)^2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right ..
  · rw [sizeSq,div_le_iff₀ hn,mul_comm (_^2)] at hb
    exact hb.trans (by gcongr;exact le_max_left ..)
  · rw [pair,← Complex.ofReal_natCast,Complex.div_ofReal_re,abs_div,
      abs_of_pos hn,le_div_iff₀ hn] at ho
    exact ho

end SingleRow
end Kpz.ThermalTransport.FiniteRow

