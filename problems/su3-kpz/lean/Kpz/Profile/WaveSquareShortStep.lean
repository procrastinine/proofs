module

public import Kpz.Profile.WaveSquareShortSymbol
public import Kpz.Profile.WaveSquareCurve

/-!
# An operator remainder for the exact coupled square

After the new edge has been rescaled to unit duration, its disk norm
bounds both remainders. The error between the exact change and its
expansion is cubic in the square root of the time increment.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

open Disk Schur Square.Cauchy Symbol

variable {n : ℕ} {X : Disk.Table.Edge n} {h : ℝ} {e : Bool} {A : Disk.Table n}

def edgeCost (X : Disk.Table.Edge n) := 8*(n:ℝ)^2*Disk.Table.size 0 X

lemma edgeCost_pos (X : Disk.Table.Edge n) : 0 ≤ edgeCost X :=
  mul_nonneg (by positivity) (Disk.Table.size_pos _ _)

lemma linearEdge_bound (hX : Disk.Table.Ready X) (e : Bool) :
    ‖linearEdge (multiplierAt e) X‖ ≤ edgeCost X := by
  rw [edgeCost,show 8*(n:ℝ)^2*Disk.Table.size 0 X = n^2*(Disk.Table.size 0 X*8) by ring]
  apply colours_norm
  intro i j
  rw [linearEdge,paint,Matrix.of_apply,norm_smul]
  exact mul_le_mul (hX.jet_bound i j) ((multiplierAt_norm e).trans (by norm_num))
    (norm_nonneg _) (Disk.Table.size_pos _ _)

lemma secondEdge_bound (hX : Disk.Table.Ready X) (e b : Bool) :
    ‖secondEdge b (multiplierAt e) X‖ ≤ edgeCost X := by
  rw [edgeCost,show 8*(n:ℝ)^2*Disk.Table.size 0 X = n^2*(Disk.Table.size 0 X*8) by ring]
  apply colours_norm
  intro i j
  rw [secondEdge,paint,Matrix.of_apply,norm_smul]
  have h₂ := (norm_mul_le _ _).trans (mul_le_mul (multiplierAt_norm e)
    (multiplierAt_norm e) (norm_nonneg _) zero_le_two)
  exact mul_le_mul (hX.bend_bound b i j) (h₂.trans (by norm_num))
    (norm_nonneg _) (Disk.Table.size_pos _ _)

def Scaled (A : Disk.Table n) (e : Bool) (X : Disk.Table.Edge n) (h : ℝ) : Prop :=
  ∀ z : ℂ, Disk.Table.value X (h*z) = A.read e false z

lemma Scaled.symbol (hA : Scaled A e X h) (b : Bool) :
    short e b h X = if b then dualFlag A e false else flag A e false := by
  cases b
  · ext i j x
    exact congrArg (fun D : MatrixAt n => D i j) (hA (coordinate e x))
  ext i j x
  change ((Disk.Table.value X (conj ((h:ℂ)*coordinate e x)))ᴴ i j) = _
  rw [map_mul,Complex.conj_ofReal,hA _]
  rfl

lemma Scaled.applied (hA : Scaled A e X h) (ha : A.Factorization) :
    applyMatrix (short e e h X) = (directed A e false : Colours n (Op Space)) ∧
    applyMatrix (short e (!e) h X) = ↑(directed A e false)⁻¹ := by
  cases e <;> simp [hA.symbol,directed,edgeUnit_val ha,edgeUnit_inverse ha]

lemma short_expansion (e b : Bool) (hX : Disk.Table.Ready X) (hh : 0 ≤ h) (hh' : h ≤ 1) :
    Expansion (applyMatrix (short e b h X) - 1)
      (if b = e then linearEdge (multiplierAt e) X else -linearEdge (multiplierAt e) X)
      (secondEdge b (multiplierAt e) X) h (edgeCost X) := by
  have hv := residual_bound hX e b hh hh'
  rw [residual_operator] at hv
  refine ⟨?_,secondEdge_bound hX e b,hv⟩
  split
  · exact linearEdge_bound hX e
  rw [norm_neg]
  exact linearEdge_bound hX e

lemma Scaled.expansions (hA : Scaled A e X h) (ha : A.Factorization) (hX : Disk.Table.Ready X)
    (hh : 0 ≤ h) (hh' : h ≤ 1) :
    let T := linearEdge (multiplierAt e) X
    let W := directed A e false
    Expansion ((W:Colours n (Op Space))-1) T (secondEdge e (multiplierAt e) X) h (edgeCost X) ∧
    Expansion (1-(↑W⁻¹:Colours n (Op Space))) T (-(secondEdge (!e) (multiplierAt e) X)) h (edgeCost X) := by
  have hu := short_expansion e e hX hh hh'
  have hv := short_expansion e (!e) hX hh hh'
  have he : (!e) ≠ e := by cases e <;> decide
  rw [(hA.applied ha).1,ite_eq_left rfl] at hu
  rw [(hA.applied ha).2,ite_eq_right he] at hv
  exact ⟨hu,hv.neg⟩

set_option maxHeartbeats 700000 in
theorem Scaled.change [NeZero n] (hA : Scaled A e X h) (ha : A.Factorization) (hX : Disk.Table.Ready X)
    (hh : 0 ≤ h) (hh' : h ≤ 1) {F G H : Colours n (Op Space)}
    (hp : H = ↑(directed A e false) * F * ↑(directed A e false)⁻¹)
    (hd : F-G = if e then -((1-F)*(1-↑(directed A e false)⁻¹)*G)
      else F*(1-↑(directed A e false)⁻¹)*(1-G)) :
    ‖F-H - localChange e h (multiplierAt e) G X‖ ≤
      40*h^3*(1+‖F‖+‖G‖+3*edgeCost X)^6 := by
  let _ := Circle.nontrivial
  obtain ⟨hu,hv⟩ := hA.expansions ha hX hh hh'
  have hm := edgeCost_pos X
  have he := cubic_step hu hv hh hh' (M:=1+‖F‖+‖G‖+3*edgeCost X)
    (by linarith [norm_nonneg F,norm_nonneg G]) (by linarith [norm_nonneg F,norm_nonneg G])
    (by linarith [norm_nonneg G]) (by linarith [norm_nonneg F]) e hd
  rw [increment_unit,← hp] at he
  exact he

end Kpz.Profile.UniformColour.Certificate.Square.Circle
