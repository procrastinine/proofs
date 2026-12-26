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
  locality : ∃ w, CentralBlock i N (r+w) ∧
    InBall (endSite false (edges n)) (2*w) X ∧ InBall (endSite true (edges n)) (2*w) Y ∧
    Xᴴ = X ∧ Yᴴ = Y ∧ ‖X‖ ≤ B ∧ ‖Y‖ ≤ B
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

/-- At a fixed field with zero inverse temperature, the row and both
boundary interactions must preserve the total field. -/
def Preserves : Option (One d) → Prop
  | none => True
  | some p =>
    let D := fieldMatrix η p R.α (edges R.n)
    pᴴ = p ∧ η.Conserves p ∧ Commute R.X D ∧ Commute R.Y D ∧ Commute (R.U : M _) D

def state : Option (One d) → Joint R.α d (edges R.n+1)
  | none => free η R.α (edges R.n)+R.X
  | some p => fieldMatrix η p R.α (edges R.n)

def pair (β : ℝ) (field : Option (One d) := none) := symPair (R.state field) β
  (currentWave R.α η q R.i N k) R.spin / N

def sizeSq (β : ℝ) (field : Option (One d) := none) := (symPair (R.state field) β R.spin R.spin).re / N

theorem views {field : Option (One d)} (hv : R.Preserves field) :
    ∃ E, StateView η q B r N k (free η R.α (edges R.n)+R.X) (R.state field)
      (currentWave R.α η q R.i N k) field ∧
    StateView η q B r N k (free η R.α (edges R.n)+R.Y) E
      (currentWave R.α η q R.i N k) field ∧
    ((R.state field = free η R.α (edges R.n)+R.X ∧ E = free η R.α (edges R.n)+R.Y) ∨
       R.state field = conjugate R.U⁻¹ E) := by
  cases field with
  | none => exact ⟨_,R.input.thermal,R.output.thermal,.inl ⟨rfl,rfl⟩⟩
  | some p =>
    obtain ⟨hp,hc,hx,hy,hu⟩ := hv
    obtain ⟨w,hi,h₁,h₂,h₃,h₄,h₅,h₆⟩ := R.locality
    refine ⟨_,StateView.product hp hc R.input h₁ h₃ h₅ hi hx,
      StateView.product hp hc R.output h₂ h₄ h₆ hi hy,.inr ?_⟩
    rw [state,conjugate,inv_inv,mul_assoc,← hu.eq,← mul_assoc]
    change _ = ((R.U⁻¹*R.U : unitary (Joint R.α d (edges R.n+1))):Joint R.α d (edges R.n+1)) * _
    rw [inv_mul_cancel,Submonoid.coe_one,one_mul]

theorem large {field : Option (One d)} (hv : R.Preserves field) (hc : η.Conserves q) (hN : 0 < N) (hC : 0 < C)
    (hb : R.sizeSq β field ≤ (C*(s:ℝ)^2)^2) (ho : A*s ≤ |(R.pair β field).re|) :
    LargeWave η q β B (max C (8*‖q‖)) A k s r N field := by
  have hn : 0 < (N:ℝ) := by positivity
  obtain ⟨E,h₁,h₂,hs⟩ := R.views hv
  refine ⟨R.α × Cfg d (edges R.n+1),inferInstance,inferInstance,inferInstance,_,_,_,E,_,
    chargeWave q R.T R.i N k,chargeWave q 0 R.i N k,R.U,h₁,h₂,hs,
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
