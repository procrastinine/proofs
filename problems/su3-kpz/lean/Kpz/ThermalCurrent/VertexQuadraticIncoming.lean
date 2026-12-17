import Kpz.ThermalCurrent.VertexQuadraticBlocks

/-!
# Weighted incoming spin and the physical singleton gap
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

namespace Register

variable {P} {p : ℕ} [NeZero p] {η : Bond p} {β u : ℝ} [Nonempty α] (F : P.Register p u)

lemma weighted_defect (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h u)
    (hp : Faithful ρ) (hx : X ∈ P.isotype) (η : Bond p) (β : ℝ) :
    V.cT*G.Cadj * ‖weighted ρ X‖^2 ≤
    384*u^2*(mean ρ (F.blockMap η β 0 (Xᴴ*X)) -
      ‖weighted ρ (F.blockMap η β 0 X)‖^2) := by
  let Y := F.blockMap η β 0 (Xᴴ*X) - (F.blockMap η β 0 X)ᴴ * F.blockMap η β 0 X
  have hY : 0 ≤ Y := sub_nonneg.mpr (F.block_schwarz η β 0 X)
  have ht := F.loss hN hv hr hx
  have htr : trace (F.blockMap η β 0 (Xᴴ*X)) = trace (Xᴴ*X) := by
    apply mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
      (Fintype.card α : ℂ) ≠ 0))
    rw [F.block_singleton]
    exact singleton_trace F.R _
  have hg : V.cT*G.Cadj * hn X^2 ≤ 96*u^2*(trace Y).re := by
    unfold Y
    rw [trace_sub,Complex.sub_re,htr,F.block_singleton]
    simpa only [hn_sq,singleton] using ht
  have hq : mean ρ Y = mean ρ (F.blockMap η β 0 (Xᴴ*X)) -
      ‖weighted ρ (F.blockMap η β 0 X)‖^2 := by
    rw [weighted_sq hp.nonnegative]
    simp only [Y,mean,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [← hq]
  linarith [mul_le_mul_of_nonneg_left (hp.weighted_bound X).2 (mul_pos hv G.Cadj_pos).le,
    mul_le_mul_of_nonneg_left (mean_bound hp hY).1 (sq_nonneg u)]

/-- The stationarity equation uses the law of ordinary renewal
lengths, with the positive singleton term indexed by one. -/
structure Equilibrium (F : P.Register p u) (η : Bond p) (β : ℝ) (L : Law)
    (ρ : Mat α) : Prop where
  bounds : Faithful ρ
  conserved : ∀ a, η.Conserves (F.U a)
  average : ∀ X, HasSum
    (fun n : ℕ => L.physicalWeight n * mean ρ (F.blockMap η β (n-1) X)) (mean ρ X)

variable {F} {L : Law} (H : F.Equilibrium η β L ρ)

namespace Equilibrium

def applyBlock (j : ℕ) : Module.End ℂ P.isotype :=
  (F.blockMap η β j).restrict (fun _ h => (F.block_symmetric H.conserved β j).preserves h)

def E (j : ℕ) : Module.End ℂ (P.Space ρ) :=
  (P.realize H.bounds).toLinearMap.comp
    ((H.applyBlock j).comp (P.realize H.bounds).symm.toLinearMap)

def fee (x : P.Space ρ) (j : ℕ) :=
  let X := ((P.realize H.bounds).symm x).val
  mean ρ (F.blockMap η β j (Xᴴ*X))

omit [Nonempty α] in
lemma E_apply (j : ℕ) (x : P.Space ρ) :
    (H.E j x).val = weighted ρ (F.blockMap η β j ((P.realize H.bounds).symm x).val) := rfl

lemma cost (j : ℕ) (x : P.Space ρ) :
    ‖H.E j x‖ ≤ ‖(weighted ρ).toContinuousLinearMap‖ * ‖((P.realize H.bounds).symm x).val‖ := by
  change ‖(H.E j x).val‖ ≤ _
  rw [H.E_apply]
  exact ((weighted ρ).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (F.block_bound _ _ _ _) (norm_nonneg _))

omit [Nonempty α] in
lemma square (j : ℕ) (x : P.Space ρ) : ‖H.E j x‖^2 ≤ H.fee x j := by
  change ‖(H.E j x).val‖^2 ≤ _
  rw [H.E_apply,weighted_sq H.bounds.nonnegative]
  exact mean_mono H.bounds.nonnegative (F.block_schwarz _ _ _ _)

omit [Nonempty α] in
lemma stationarity (x : P.Space ρ) :
    HasSum (fun n : ℕ => L.physicalWeight n * H.fee x (n-1)) (‖x‖^2) := by
  let X := (P.realize H.bounds).symm x
  have he := H.average (X.valᴴ*X.val)
  rw [← P.realize_norm H.bounds X,show P.realize H.bounds X = x by simp [X]] at he
  exact he

lemma loss (hN : 0 < N) (hv : 0 < V.cT) (hr : Rapid V s h u) (x : P.Space ρ) :
    V.cT*G.Cadj * ‖x‖^2 ≤ 384*u^2*(H.fee x 0 - ‖H.E 0 x‖^2) := by
  let X := (P.realize H.bounds).symm x
  have he := F.weighted_defect hN hv hr H.bounds X.property η β
  have eq : ‖weighted ρ X.val‖ = ‖x‖ := by
    change ‖(P.realize H.bounds X).val‖ = ‖x‖
    simp [X]
  rwa [eq] at he

end Equilibrium
end Register

abbrev Equilibrium [NeZero d] (P : Quadratic V α s h) (η : Bond d) (β : ℝ) (L : Law)
    (u : ℝ) (ρ : Mat α) := (P.base u).Equilibrium η β L ρ

end Quadratic
end Kpz.ThermalCurrent
