import Kpz.ThermalFlow.CellCurrent

/-!
# Loss bounds after grouping

Grouping m sites increases the defect estimate by at most m².
Tracial contraction preserves the singleton gap. A common constant
with the ordered-pair estimate can therefore be chosen using m³.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open Kpz.ThermalHierarchy Kpz.ThermalVertex Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

open scoped InnerProductSpace
open Kpz.ThermalCurrent.ScalarBlock

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {N d m n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}
    {R : Gate α d} {v : Fin N → ℝ} {η : Bond d} {ξ : Bond (d^m)}
    {s : ℕ} {Λ B D k χ β a b E : ℝ} {c : Flows}

variable [NeZero m]

lemma grouped_const (hB : 1 ≤ B) (m : ℕ) [NeZero m] : B ≤ B * (m:ℝ)^3 := by
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  exact le_mul_of_one_le_right (zero_le_one.trans hB) (one_le_pow₀ hm)

lemma cell_gap (h : Good V v A R s Λ B) (X : SpinInput η V v A R)
    (hc : ∀ i, ξ.Conserves (cellSpin (V.T i) m)) (β : ℝ)
    (L : Law) (hD : 0 < D) (hd : 2*(B*m^3)/L.w 0 ≤ D) :
    Gap L (through ξ β (cellGate R m) (A.act v)) ((Λ*s)^2) D := by
  have hb := grouped_const h.bound m
  have hg := h.gap X β L ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num)) (L.wpos 0).le).trans hd)
  exact hg.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (ScalarRegister.single_loss X hc β β) (L.wpos 0).le) (by positivity))

lemma cell_defect (h : Good V v A R s Λ B) (X : SpinInput η V v A R)
    {l x : ℝ} (hl : 0 ≤ l)
    (hx : 2 * SpinInput.variance A v * x ≤
      (l * vertexCost (cellGate R m) (A.act v))^2) :
    (Λ*s)^2 * x ≤ (B * (m:ℝ)^3) * l^2 := by
  have hc : 0 ≤ vertexCost (cellGate R m) (A.act v) := norm_nonneg _
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  have he := pow_le_pow_left₀ (mul_nonneg hl hc)
    (mul_le_mul_of_nonneg_left (vertex_cell_le R m (A.act v)) hl) 2
  rw [← mul_assoc] at he
  refine (h.defect X (hx.trans he)).trans ?_
  rw [mul_pow,mul_comm (l^2),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by decide)) (zero_le_one.trans h.bound))
    (sq_nonneg _)

omit [NeZero m] in
lemma cell_early (h : Commute R.R (auxHom α _ (A.act v) + siteHom α _ (V.act v)))
    (ξ : Bond (d^m)) (L : Law) (hp : 0 < χ) :
    let q := cellSpin (V.act v) m
    ‖ξ.jcur2 q‖ * vertexCost (cellGate R m) (A.act v) / χ * L.widthMoment 2 ≤
      phaseCost ξ q L / χ := by
  have hw := ThermalCurrent.moment_nonneg L 2
  dsimp only
  rw [phaseCost,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (vertex_cost_le (rotate_group h m)) (norm_nonneg _)) hw) hp.le

end Kpz.ThermalFlow
