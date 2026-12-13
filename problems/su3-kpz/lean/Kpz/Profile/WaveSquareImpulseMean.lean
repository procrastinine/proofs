module

public import Kpz.Profile.WaveSquareImpulse
public import Kpz.Profile.WaveSquareCircle

/-!
# The two oriented drift formulas

All terms linear in the noise vanish. Each remaining expectation uses
either the mean quadratic coefficient or the contraction of two linear
coefficients. The two half-space identities then act on the normalized
colour trace.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

open Disk Disk.Table

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] {n : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {F : Ω → Colours n R}

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] in
lemma integrable.neg (hf : integrable F ν) : integrable (fun ω => -F ω) ν :=
  fun i j => (hf i j).neg

omit [NormedAlgebra ℂ R] in
lemma integrable.scale (hf : integrable F ν) (r : ℝ) :
    integrable (fun ω => r • F ω) ν := fun i j => (hf i j).smul r

lemma average_neg [CompleteSpace R] (F : Ω → Colours n R) (ν : Measure Ω) :
    average (fun ω => -F ω) ν = -average F ν := by
  ext i j : 1
  exact integral_neg (fun ω => F ω i j)

lemma average_scale (F : Ω → Colours n (Schur.Op Circle.Space)) (ν : Measure Ω) (r : ℝ) :
    average (fun ω => r • F ω) ν = r • average F ν := by
  ext i j : 1
  change (∫ ω, r • F ω i j ∂ν) = r • ∫ ω, F ω i j ∂ν
  exact integral_smul (μ:=ν) r (fun ω => F ω i j)

variable {μ : Measure (Edge n)}

def penalty (e : Bool) (f : R) (B : Colours n R) (X : Edge n) :=
  -(B*secondEdge (!e) f X + secondEdge e f X * B)

def middle (e : Bool) (f : R) (B : Colours n R) (X : Edge n) :=
  quadratic B (firstVariation e B (linearEdge f X)) (secondEdge e f X)
    (-(secondEdge (!e) f X)) (linearEdge f X)

omit [NormedAlgebra ℝ R] in
lemma middle_bottom (f : R) (B : Colours n R) (X : Edge n) :
    middle false f B X = penalty false f B X + B*paired f 1 X +
      (paired f B X * B - B * paired f B X) := by
  rw [middle,firstVariation,ite_eq_right (by decide : ¬false = true),bottom_quadratic]
  simp [penalty,paired,sub_eq_add_neg,add_comm]

omit [NormedAlgebra ℝ R] in
lemma middle_side (f : R) (B : Colours n R) (X : Edge n) :
    middle true f B X = penalty true f B X + paired f 1 X*B +
      (B * paired f B X - paired f B X * B) := by
  rw [middle,firstVariation,ite_eq_left rfl,side_quadratic]
  simp [penalty,paired,sub_eq_add_neg,add_comm]

def lead (e : Bool) (f : R) (B : Colours n R) := if e then sideLead f B else bottomLead f B

def source (n : ℕ) (e : Bool) (f p : R) :=
  (if e then -principal f p else principal f p) + small n f p

omit [NormedAlgebra ℝ R] in
lemma lead_av [NeZero n] (e : Bool) (f : R) (B : Colours n R)
    (h : if e then Outside B (block n f) else Inside B (block n f)) :
    av (lead e f B) = source n e f (av B) := by
  cases e
  · exact bottom_av f B h
  exact side_av f B h

variable [CompleteSpace R] (h : IncrementLaw μ)

include h

lemma penalty_average (e : Bool) (f : R) (B : Colours n R) :
    integrable (penalty e f B) μ ∧ average (penalty e f B) μ = drift f B := by
  have h₁ := secondEdge_integrable h (!e) f
  have h₂ := secondEdge_integrable h e f
  refine ⟨((h₁.left B).add (h₂.right B)).neg,?_⟩
  unfold penalty
  rw [average_neg,average_add (h₁.left B) (h₂.right B),average_left h₁,average_right h₂,
    average_secondEdge h,average_secondEdge h]
  simp [drift,smul_add,add_comm]

lemma middle_average (e : Bool) (f : R) (B : Colours n R) :
    integrable (middle e f B) μ ∧ average (middle e f B) μ = lead e f B := by
  obtain ⟨h₀,he⟩ := penalty_average h e f B
  have h₁ := paired_integrable h f 1
  have h₂ := paired_integrable h f B
  cases e
  · rw [funext (middle_bottom f B)]
    refine ⟨(h₀.add (h₁.left B)).add ((h₂.right B).sub (h₂.left B)),?_⟩
    rw [average_add (h₀.add (h₁.left B)) ((h₂.right B).sub (h₂.left B)),
      average_add h₀ (h₁.left B),average_sub (h₂.right B) (h₂.left B),he,
      average_left h₁,average_right h₂,average_left h₂,average_paired h,average_paired h]
    rfl
  rw [funext (middle_side f B)]
  refine ⟨(h₀.add (h₁.right B)).add ((h₂.left B).sub (h₂.right B)),?_⟩
  rw [average_add (h₀.add (h₁.right B)) ((h₂.left B).sub (h₂.right B)),
    average_add h₀ (h₁.right B),average_sub (h₂.left B) (h₂.right B),he,
    average_right h₁,average_left h₂,average_right h₂,average_paired h,average_paired h]
  rfl

theorem mean_local (e : Bool) (r : ℝ) (f : Schur.Op Circle.Space) (B : Colours n (Schur.Op Circle.Space)) :
    (∫ X, av (localChange e r f B X) ∂μ) = r^2 • av (lead e f B) := by
  obtain ⟨hi,he⟩ := middle_average h e f B
  have hv := linearEdge_integrable h f
  have hl := (hv.left B).sub (hv.right B)
  let G := fun X => B * linearEdge f X - linearEdge f X * B
  have ha : average G μ = 0 := by
    unfold G
    rw [average_sub (hv.left B) (hv.right B),average_left hv,average_right hv,
      average_linearEdge h,mul_zero,zero_mul,sub_zero]
  change (∫ X, av (r • G X + r^2 • middle e f B X) ∂μ) = _
  change integrable G μ at hl
  refine (av_average ((hl.scale r).add (hi.scale (r^2)))).symm.trans ?_
  rw [average_add (hl.scale r) (hi.scale (r^2))]
  erw [average_scale G μ r,average_scale (middle e f B) μ (r^2),he,ha]
  have h₀ : r • (0 : Colours n (Schur.Op Circle.Space)) = 0 := smul_zero r
  rw [h₀,zero_add]
  exact av.map_smul_of_tower _ _

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
