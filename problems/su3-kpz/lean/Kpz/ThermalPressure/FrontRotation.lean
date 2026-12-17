import Kpz.YangianBoundary.OrderedOverlap
import Kpz.ThermalTransport.SingleTrace

/-!
# The Yangian commutator of a transported spin
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

omit [NeZero d] in
lemma incoming_ad (L : ℕ) [NeZero L] (q : One d) (b : Fin N) :
    adM (loc 0 q) (incoming V L b) =
      (1/2:ℂ) • adM (loc 0 q) (ordered V (V.T b) L) := by
  have hz := triangle_free (V:=V) b (l:=nodes (plain L)) (M:=loc 0 q) (fun j hj a =>
    loc_comm (show (0:Fin L) ≠ j by
      exact fun h => not_probe (plain L) (h.symm ▸ hj)) q (V.T a))
  rw [← map_smul,← triangle_plain,triangle,BoundaryRow.incoming,map_add,map_sub,ad_eq_zero hz.eq,
    sub_zero,add_zero]

def brought (Q : RationalSquare V) (L : ℕ) [NeZero L] (t : ℝ) :
    Obs d L →ₗ[ℂ] Obs d L :=
  (LinearMap.mulRight ℂ (row Q (plain L) t)ᴴ).comp
    (LinearMap.mulLeft ℂ (row Q (plain L) t))

lemma brought_mul (L : ℕ) [NeZero L] (t : ℝ) (A B : Obs d L) :
    brought Q L t (A * B) = brought Q L t A * brought Q L t B := by
  let U := row Q (plain L) t
  change U * (A * B) * Uᴴ = U * A * Uᴴ * (U * B * Uᴴ)
  have he : Uᴴ * U = 1 := (row_unitary Q (plain L) t).1
  rw [Matrix.mul_assoc (U * A) Uᴴ, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ,
    he,one_mul]
  simp only [Matrix.mul_assoc]

lemma brought_ad (L : ℕ) [NeZero L] (t : ℝ) (A B : Obs d L) :
    brought Q L t (adM A B) = adM (brought Q L t A) (brought Q L t B) := by
  rw [ad_apply,map_sub,brought_mul,brought_mul,ad_apply]

lemma carry_extract (L : ℕ) [NeZero L] (t : ℝ) :
    let Z := ∑ b, (v b:ℂ) • incoming V L b
    let P := loc (0:Fin L) (V.act v)
    let Y := ordered V (V.act v) L
    adM P Z = (1/2:ℂ) • adM P Y ∧
      brought Q L t (t • P + Z) = t • P - (1/2:ℂ) • Y := by
  intro Z P Y
  constructor
  · simp only [Z,P,Y,ordered_direction,map_sum,map_smul,incoming_ad,Finset.smul_sum]
    exact sum_congr rfl fun i _ => smul_comm _ _ _
  have he := congrArg (fun f : Fin N → Obs d L => ∑ b, (v b:ℂ) • f b)
    (funext (fun b => exchange_basis Q t b L))
  have hh : row Q (plain L) t * (t • P + Z) = (t • P - (1/2:ℂ) • Y) * row Q (plain L) t := by
    rw [show Y = _ from ordered_direction V v L]
    simp only [P,Z,Rep.act,loc_sum,loc_smul,← Complex.coe_smul,Finset.smul_sum,
      Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Matrix.mul_add,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,
      smul_comm (v _:ℂ) (t:ℂ),smul_comm (v _:ℂ) (1/2:ℂ)] at he ⊢
    exact he
  change row Q (plain L) t * _ * (row Q (plain L) t)ᴴ = _
  rw [hh,Matrix.mul_assoc,(row_unitary Q (plain L) t).2,mul_one]

lemma carry_commutator (L : ℕ) [NeZero L] (t : ℝ) :
    let P := loc (0:Fin L) (V.act v)
    let Y := ordered V (V.act v) L
    adM (brought Q L t P) Y + brought Q L t (adM P Y) =
      (2:ℂ) • adM (t • brought Q L t P) P := by
  intro P Y
  obtain ⟨h₁,h₂⟩ := carry_extract Q v L t
  have he := brought_ad Q L t P (t • P + ∑ b, (v b:ℂ) • incoming V L b)
  rw [h₂,map_add,← Complex.coe_smul,map_smul,ad_eq_zero (Commute.refl _).eq,
    smul_zero,zero_add,show adM P _ = _ from h₁,map_smul,map_sub,map_smul,map_smul] at he
  rw [← Complex.coe_smul,show adM ((t:ℂ) • brought Q L t P) P =
    (t:ℂ) • adM (brought Q L t P) P from by rw [ad_apply,ad_apply,
      Matrix.smul_mul, Matrix.mul_smul,smul_sub]]
  linear_combination (norm:=module) (2:ℂ) • he

omit [NeZero d] [NeZero L] in
lemma scaled_coefficients (c : Flows) {f : ℝ → Obs d L} (hf : Smooth f) :
    coefficients c (fun t => t • f t) = coefficients (lower c) f := by
  let T := Finsupp.linearCombination ℝ (fun n => jet f n)
  change _ = T (lower c)
  rw [lower_sum,map_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [map_smul,map_smul,jet,variable_derivative hf]
  simp [T,axis,jet]

def bracketRight (A : Obs d L) : Obs d L →ₗ[ℝ] Obs d L :=
  (-adM A).restrictScalars ℝ

omit [NeZero d] [NeZero L] in
lemma bracketRight_apply (A B : Obs d L) : bracketRight A B = adM B A := by
  change -adM A B = _
  rw [ad_apply,ad_apply,neg_sub]

lemma far_commutator (h : width c + 2 ≤ L) :
    spinDeriv (far Q L c (V.act v)) (ordered V (V.act v) L) =
      -coefficients c (fun t => brought Q L t
        (spinDeriv (loc 0 (V.act v)) (ordered V (V.act v) L))) := by
  let P := loc (0:Fin L) (V.act v)
  let Y := ordered V (V.act v) L
  let f := carry Q (plain L) (fun _ => P)
  let g := carry Q (plain L) (fun _ => adM P Y)
  have hf : Smooth f := smooth_carry Q _ contDiff_const
  have hg : Smooth g := smooth_carry Q _ contDiff_const
  let T := (2:ℝ) • bracketRight P
  have he (t : ℝ) : bracketRight Y (f t) + g t = T (t • f t) := by
    rw [bracketRight_apply]
    simp only [T, LinearMap.smul_apply,bracketRight_apply,← Complex.coe_smul,
      Complex.ofReal_ofNat]
    exact carry_commutator Q v L t
  have hh := congrArg (coefficients c) (funext he)
  rw [coefficients_add _ (smooth_linear _ hf) hg,coefficients_map _ hf,
    coefficients_map _ (show Smooth (fun t => t • f t) from contDiff_id.smul hf),
    scaled_coefficients c hf] at hh
  have hz : Commute (far Q L (lower c) (V.act v)) P :=
    (commute_separate (loc_before (0:Fin L) (V.act v))
      ((far_after Q (show width (lower c)+2 ≤ L from by have := width_lower c; omega)
        (V.act v)).weaken (by simp; have := width_lower c; omega))).symm
  simp only [T,LinearMap.smul_apply,bracketRight_apply] at hh
  rw [show adM (coefficients (lower c) f) P = 0 from ad_eq_zero hz.eq,
    smul_zero] at hh
  have eh := eq_neg_of_add_eq_zero_left hh
  let S := (Complex.I • LinearMap.id : Module.End ℂ (Obs d L)).restrictScalars ℝ
  have hS : coefficients c (fun t => brought Q L t (spinDeriv P Y)) =
      Complex.I • coefficients c g := by
    simp only [spinDeriv, ← ad_apply,map_smul]
    exact coefficients_map c hg S
  rw [show loc (0:Fin L) (V.act v) = P from rfl,
    show ordered V (V.act v) L = Y from rfl,hS,spinDeriv,← ad_apply]
  exact (congrArg (fun X => Complex.I • X) eh).trans (smul_neg _ _)

end Kpz.ThermalPressure
