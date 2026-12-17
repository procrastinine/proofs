import Kpz.ThermalCurrent.VertexRules

/-!
# Two commutator bounds suffice for all four local estimates

For a skew unitary, the change in a conjugated observable is a double
commutator. When a fresh input is traced at the output, this identity
lets the two local gains multiply.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

variable {D M r : ℝ}

structure CommBounds (R : Gate α d) (A : Rep G α) (V : Rep G (Fin d))
    (r : ℝ) (i : Fin n) : Prop where
  fresh : ∀ {D M : ℝ} {Y : Joint α d n},
    Regular (gen A d n) D M Y → (SU α i).Comm Y →
    Regular (gen A d n) (D+2*deg V) (r*D*M) (adM (R.Rg i) Y)
  trace : ∀ {D M : ℝ} {Y : Joint α d n},
    Regular (gen A d n) D M Y →
    Regular (gen A d n) (D+2*deg V) (r*(D+2*deg V)*M)
      ((SU α i).ptr (adM (R.Rg i) Y))

variable [Nonempty α] [NeZero d]

theorem CommBounds.create (h : CommBounds R A V r i)
    (hr : Rotates R A V) (hz : Turn.Valid (R.Rg i)) (hn : 0 ≤ r)
    (hy : Regular (gen A d n) D M Y) (hf : (SU α i).Comm Y) :
    Regular (gen A d n) (D+4*deg V) (r*(D+4*deg V)*M) (vertexDelta R i Y) := by
  have he : vertexDelta R i Y = R.Rg i * adM (R.Rg i) Y := by
    rw [vertexDelta_apply,hz.1,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc, hz.square,
      Matrix.neg_mul, Matrix.neg_mul,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_assoc]
    abel
  rw [he]
  have hd := deg_nonneg V
  have hm := hy.nonneg
  refine ((regular_gate hr i).mul (h.fresh hy hf)).mono (by linarith) ?_
  rw [one_mul]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem CommBounds.erase (h : CommBounds R A V r i)
    (hr : Rotates R A V) (hz : Turn.Valid (R.Rg i)) (hn : 0 ≤ r)
    (hy : Regular (gen A d n) D M Y) :
    Regular (gen A d n) (D+4*deg V) (r*(D+4*deg V)*M)
      ((SU α i).ptr (vertexDelta R i Y)) := by
  have hv := deg_nonneg V
  have hm := hy.nonneg
  rw [trace_difference hz]
  refine ((h.trace (regular_comm hr i hy)).smul (1/2)).mono (by linarith) ?_
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  calc _ = r * (D+deg V+2*deg V) * M := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hn) hm

omit [Nonempty α] [NeZero d] in
theorem CommBounds.both (h : CommBounds R A V r i)
    (hz : Turn.Valid (R.Rg i)) (hn : 0 ≤ r) (hy : Regular (gen A d n) D M Y)
    (hf : (SU α i).Comm Y) :
    Regular (gen A d n) (D+4*deg V) ((r*(D+4*deg V))^2*M)
      ((SU α i).ptr (vertexDelta R i Y)) := by
  have hv := deg_nonneg V
  have hm := hy.nonneg
  have hd := hy.radius
  rw [trace_difference hz]
  refine ((h.trace (h.fresh hy hf)).smul (1/2)).mono (by linarith) ?_
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  refine (mul_le_of_le_one_left (by positivity) (by norm_num : (1/2:ℝ) ≤ 1)).trans ?_
  rw [show D+2*deg V+2*deg V = D+4*deg V by ring,sq,mul_assoc (r*(D+4*deg V))]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem comm_rules (hr : Rotates R A V) (hn : 0 ≤ r)
    (hz : ∀ {n : ℕ} (i : Fin n), Turn.Valid (R.Rg i))
    (hc : ∀ {n : ℕ} (i : Fin n), CommBounds R A V r i) :
    Rules R A (4*deg V) r := by
  have hd := deg_nonneg V
  exact ⟨by positivity,hn,fun i hy => (regular_stay hr i hy).mono (by linarith) le_rfl,
    fun i => (hc i).create hr (hz i) hn,fun i => (hc i).erase hr (hz i) hn,
    fun i => (hc i).both (hz i) hn⟩

end Sparse
end Kpz.ThermalCurrent
