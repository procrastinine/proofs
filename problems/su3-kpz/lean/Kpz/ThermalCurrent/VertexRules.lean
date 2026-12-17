import Kpz.ThermalCurrent.VertexChange
import Kpz.ThermalCurrent.VertexSpinSpan

/-!
# Four local estimates for a sweep over sparse sites

A gate contributes at most g to the register derivative bound.
Whenever the gate must change an input independent of the site,
or a difference must survive a trace there, the norm gains one
factor of r times the new bound. The two gains multiply.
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

variable {D M : ℝ}


variable {g r : ℝ}

structure Rules (R : Gate α d) (A : Rep G α) (g r : ℝ) : Prop where
  radius : 0 ≤ g
  rate : 0 ≤ r
  stay : ∀ {n : ℕ} {D M : ℝ} {Y : Joint α d n} (i : Fin n),
    Regular (gen A d n) D M Y → Regular (gen A d n) (D+g) M (localPass R i Y)
  create : ∀ {n : ℕ} {D M : ℝ} {Y : Joint α d n} (i : Fin n),
    Regular (gen A d n) D M Y → (SU α i).Comm Y →
      Regular (gen A d n) (D+g) (r*(D+g)*M) (vertexDelta R i Y)
  erase : ∀ {n : ℕ} {D M : ℝ} {Y : Joint α d n} (i : Fin n),
    Regular (gen A d n) D M Y →
      Regular (gen A d n) (D+g) (r*(D+g)*M) ((SU α i).ptr (vertexDelta R i Y))
  both : ∀ {n : ℕ} {D M : ℝ} {Y : Joint α d n} (i : Fin n),
    Regular (gen A d n) D M Y → (SU α i).Comm Y →
      Regular (gen A d n) (D+g) ((r*(D+g))^2*M) ((SU α i).ptr (vertexDelta R i Y))

variable [NeZero d] [Nonempty α] {z c : ℂ}

theorem regular_stay (hr : Rotates R A V) (i : Fin n) (hy : Regular (gen A d n) D M Y) :
    Regular (gen A d n) (D+2*deg V) M (localPass R i Y) := by
  refine (((regular_gate_star hr i).mul hy).mul (regular_gate hr i)).mono
    (le_of_eq (by ring)) (by simp)

theorem regular_comm (hr : Rotates R A V) (i : Fin n) (hy : Regular (gen A d n) D M Y) :
    Regular (gen A d n) (D+deg V) (2*M) (adM (R.Rg i) Y) := by
  have ht := (regular_gate hr i).mul hy
  rw [add_comm] at ht
  simpa only [ad_apply,one_mul,mul_one,two_mul] using ht.sub (hy.mul (regular_gate hr i))

theorem regular_create (hr : Rotates R A V) (h : Linear A V z c (R.Rg (r:=n)))
    (hz : Turn.Valid (R.Rg i)) (hy : Regular (gen A d n) D M Y) (hf : (SU α i).Comm Y) :
    Regular (gen A d n) (D+2*deg V) (‖z‖ * d * Turn.cost V * (D+2*deg V) * M)
      (vertexDelta R i Y) := by
  have he : vertexDelta R i Y = R.Rg i * adM (R.Rg i) Y := by
    rw [vertexDelta_apply,hz.1,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc, hz.square,
      Matrix.neg_mul, Matrix.neg_mul,Matrix.neg_mul,Matrix.one_mul,Matrix.mul_assoc]
    abel
  rw [he]
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hv := deg_nonneg V
  have hc := Turn.cost_nonneg V
  have hm := hy.nonneg
  have hu := hy.radius
  refine ((regular_gate hr i).mul (h.create hf hy)).mono (by linarith) ?_
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hd) hc)
    (by linarith : D ≤ D+2*deg V) hu (by positivity)) hm

omit [Nonempty α] [NeZero d] in
theorem trace_difference (hz : Turn.Valid (R.Rg i)) (Y : Joint α d n) :
    (SU α i).ptr (vertexDelta R i Y) =
      (1/2:ℂ) • (SU α i).ptr (adM (R.Rg i) (adM (R.Rg i) Y)) := by
  rw [vertexDelta_apply,hz.double,add_sub_cancel_left,MU.ptr_smul]

theorem regular_erase (hr : Rotates R A V) (h : Linear A V z c (R.Rg (r:=n)))
    (hz : Turn.Valid (R.Rg i)) (hy : Regular (gen A d n) D M Y) :
    Regular (gen A d n) (D+2*deg V) (‖z‖ * d * Turn.cost V * (D+2*deg V) * M)
      ((SU α i).ptr (vertexDelta R i Y)) := by
  have hv := deg_nonneg V
  have hc := Turn.cost_nonneg V
  have hm := hy.nonneg
  have hl : D + deg V ≤ D+2*deg V := by linarith
  rw [trace_difference hz]
  refine ((h.erase i (regular_comm hr i hy)).smul (1/2)).mono hl ?_
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  calc _ = ‖z‖ * d * Turn.cost V * (D+deg V) * M := by ring
       _ ≤ _ := by gcongr


omit [Nonempty α] in
theorem regular_both (h : Linear A V z c (R.Rg (r:=n)))
    (hz : Turn.Valid (R.Rg i)) (hy : Regular (gen A d n) D M Y) (hf : (SU α i).Comm Y) :
    Regular (gen A d n) (D+2*deg V) ((‖z‖ * d * Turn.cost V * (D+2*deg V))^2 * M)
      ((SU α i).ptr (vertexDelta R i Y)) := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hv := deg_nonneg V
  have hc := Turn.cost_nonneg V
  have hm := hy.nonneg
  have hu := hy.radius
  have hl : D ≤ D+2*deg V := by linarith
  have hr : ‖z‖ * Turn.cost V ≤ ‖z‖ * d * Turn.cost V :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hd) hc
  rw [trace_difference hz]
  refine ((h.erase i (h.create hf hy)).smul (1/2)).mono hl ?_
  rw [show ‖(1/2:ℂ)‖ = (1/2:ℝ) by norm_num]
  refine (mul_le_of_le_one_left (by positivity) (by norm_num : (1/2:ℝ) ≤ 1)).trans ?_
  rw [sq,mul_assoc (‖z‖ * d * Turn.cost V * (D+2*deg V))]
  gcongr

theorem rules (hr : Rotates R A V) (h : ∀ n : ℕ, Linear A V z c (R.Rg (r:=n)))
    (hz : ∀ {n : ℕ} (i : Fin n), Turn.Valid (R.Rg i)) :
    Rules R A (2*deg V) (‖z‖ * d * Turn.cost V) := by
  have hv := deg_nonneg V
  have hc := Turn.cost_nonneg V
  exact ⟨by positivity, by positivity, fun i => regular_stay hr i,
    fun i => regular_create hr (h _) (hz i),fun i => regular_erase hr (h _) (hz i),
    fun i => regular_both (h _) (hz i)⟩

end Sparse
end Kpz.ThermalCurrent
