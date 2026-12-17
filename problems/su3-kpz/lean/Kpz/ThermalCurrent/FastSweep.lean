import Kpz.ThermalCurrent.LaxChange
import Kpz.ThermalCurrent.VertexBound
import Kpz.ThermalCurrent.VertexPair

/-!
# Leading terms of a sweep at large rapidity

After the normalized register trace the first two terms are exactly the
total spin and the ordered Yangian charge. The error grows at most
cubically with the interval length, so that all thermal blocks can be
summed without cutting off their lengths.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}


variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)


def spinFactor (s : ℕ) (u : ℝ) : ℝ :=
  F.κX^2 * S.𝔤.Cadj * (F.aux s).cT / (2*(u^2+F.W s))

def pairFactor (s : ℕ) (u : ℝ) : ℝ :=
  F.κX^3 * S.𝔤.Cadj * (F.aux s).cT * u / (2*(u^2+F.W s)^2)

def traceFactor (s : ℕ) (u : ℝ) : ℝ :=
  F.κX^2 * S.𝔤.Cadj / (2*(u^2+F.W s)) * (∑ b, ‖S.V.T b‖) *
    Real.sqrt ((N:ℝ) * (F.aux s).cT)

def errorFactor (s : ℕ) (u : ℝ) : ℝ :=
  traceFactor F s u * scatteringSize F s u ^ 2

include hs h₁ in
theorem traceFactor_nonneg : 0 ≤ traceFactor F s u := by
  have hd := lax_W_pos F h₁ hs u
  have hc := S.𝔤.Cadj_pos
  unfold traceFactor
  positivity

include hs h₁ in
theorem errorFactor_nonneg : 0 ≤ errorFactor F s u :=
  mul_nonneg (traceFactor_nonneg F h₁ hs u) (sq_nonneg _)

open OrderedSweep

variable [NeZero d] [Nonempty (ι s)]

theorem fast_sweep (v : Fin N → ℝ) (n : ℕ) :
    ‖ptrA (registerSweep (laxGate F h₁ s hs u) ((F.aux s).act v) n) -
      (spinFactor F s u:ℂ) • Block.sumSpin (S.V.act v) n -
      (pairFactor F s u:ℂ) • ordered S.V (S.V.act v) n‖ ≤
      errorFactor F s u * ‖S.V.act v‖ * n^3 := by
  let X := auxHom (ι s) (Cfg d n) ((F.aux s).act v)
  let Z := fun i : Fin n => thA i (F.Z s)
  let Y := fun i : Fin n => (Complex.I * u / ((u^2+F.W s:ℝ):ℂ)) • adM X (Z i)
  have ho (i j : Fin n) (h : i ≠ j) : VertexOff S.V i (Y j) := by
    have hx := VertexOff.aux S.V i ((F.aux s).act v) (α := ι s)
    have hz := VertexOff.vertex S.V h (F.Z s)
    exact ((hx.mul hz).sub (hz.mul hx)).smul _
  have he := traced_bound (X := X) (Y := Y) (scatteringSize_nonneg F s u)
    (norm_nonneg _) (change_aux F h₁ hs u v) (change_norm F h₁ hs u)
    (change_linear F h₁ hs u v) (traceFactor_nonneg F h₁ hs u)
    (fun i => VertexOff.aux _ i _) ho (fun _ _ h => vertex_delta_trace_bound F h₁ hs u h)
    univ
  have ht : ptrA (auxHom (ι s) (Cfg d n) ((F.aux s).act v)) = 0 := by
    change trL ((F.aux s).act v ⊗ₖ (1 : Obs d n)) = 0
    rw [trL_kron, (F.aux s).ntr_act, zero_smul]
  unfold mixedError Y Z X at he
  rw [full, pairs_full, ← ptrAL_apply, map_sub, map_sub, map_sub,
    ptrAL_apply, ptrAL_apply, ptrAL_apply, ptrAL_apply, ht, sub_zero,
    vertex_pair_sum, vertex_spin_sum, card_univ, Fintype.card_fin] at he
  refine he.trans (le_of_eq ?_)
  unfold errorFactor
  ring

end Kpz.ThermalCurrent
