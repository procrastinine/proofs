import Kpz.ThermalPressure.FrontRotation
import Kpz.Yangian.CasimirDual

/-!
# The trace of the Yangian commutator at a finite end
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

variable (f : Obs d L →ₗ[ℂ] ℂ)

lemma invariant_single (hi : ∀ w, rotationZero f (V.act w)) (h₁ : f 1 = 1)
    (q : One d) : f (loc 0 q) = ntr q := by
  let F := f.comp (locL 0)
  let R : One d →ₗ[ℂ] ℂ := ((Fintype.card (Fin d):ℂ)⁻¹ • traceLinearMap (Fin d) ℂ ℂ)
  have he (A : One d) : (F - R) A = f (loc 0 A) - ntr A := rfl
  rw [← sub_eq_zero,← he]
  refine dual_zero_of_ad V _ ?_ ?_ _
  · rw [he,loc_one,h₁,ntr_one,sub_self]
  intro a A
  have h := hi (Pi.single a 1)
  rw [V.act_single] at h
  rw [he, ← total_ad, h, ad_apply,ntr_sub,ntr_mul_comm,sub_self,sub_self]

lemma evaluate_cut (hi : ∀ w, rotationZero f (V.act w)) (h₁ : f 1 = 1) (hL : 1 < L) :
    let q := V.act v
    f (spinDeriv (loc 0 q) (ordered V q L)) =
      -(G.Cadj:ℂ) * (f (loc 0 q * charge q) - ntr (q*q)) := by
  intro q
  have ht (a : Fin N) : rotationZero f (V.T a) := by
    simpa only [V.act_single] using hi (Pi.single a 1)
  let j : Fin L := ⟨1,hL⟩
  have hl : left j q = loc 0 q := by
    have e : Iio j = ({0} : Finset (Fin L)) := by
      ext i
      rw [mem_Iio,mem_singleton]
      rw [Fin.lt_def,Fin.ext_iff,Fin.val_zero]
      exact Nat.lt_one_iff
    rw [left,e,sum_singleton]
  have hr : right j q = charge q - loc 0 q := by
    rw [← hl,BoundaryRow.right_segment,BoundaryRow.left_segment,charge_split q j,add_sub_cancel_left]
  have h := crossing_functional f j v ht (hi v)
  rw [show left j (V.act v) = _ from hl,show right j (V.act v) = _ from hr,
    Matrix.mul_sub, map_sub, loc_mul_loc,invariant_single f hi h₁] at h
  exact h

lemma brought_one (L : ℕ) [NeZero L] (t : ℝ) :
    brought Q L t 1 = 1 := by
  change row Q (plain L) t * 1 * _ = _
  rw [mul_one,(row_unitary Q (plain L) t).2]

lemma brought_charge (L : ℕ) [NeZero L] (t : ℝ) :
    brought Q L t (charge (V.act v)) = charge (V.act v) := by
  change row Q (plain L) t * _ * _ = _
  rw [(row_spin Q (plain L) t v).eq,Matrix.mul_assoc,(row_unitary Q (plain L) t).2,mul_one]

lemma brought_zero (hi : ∀ w, rotationZero f (V.act w)) (t : ℝ) :
    ∀ w, rotationZero (f.comp (brought Q L t)) (V.act w) := by
  intro w A
  change f (brought Q L t (adM (charge (V.act w)) A)) = 0
  rw [brought_ad,brought_charge]
  exact hi w _

lemma evaluate_brought (hi : ∀ w, rotationZero f (V.act w)) (h₁ : f 1 = 1)
    (hL : 1 < L) (t : ℝ) :
    let q := V.act v
    f (brought Q L t (spinDeriv (loc 0 q) (ordered V q L))) =
      -(G.Cadj:ℂ) * (f (brought Q L t (loc 0 q) * charge q) - ntr (q*q)) := by
  intro q
  have ht := evaluate_cut v (f.comp (brought Q L t)) (brought_zero Q f hi t)
    (by rw [LinearMap.comp_apply,brought_one,h₁]) hL
  simp only [LinearMap.comp_apply,brought_mul,brought_charge] at ht
  exact ht

omit [NeZero d] [NeZero L] in
lemma scalar_jet {F G : ℝ → Obs d L} (hF : Smooth F) (hG : Smooth G)
    (g : Obs d L →ₗ[ℂ] ℂ) {a : ℂ} (he : ∀ t, f (F t) = g (G t) + a)
    (h₁ : f 1 = 1) (c : Flows) :
    f (coefficients c F) = g (coefficients c G) + (c 0:ℂ)*a := by
  let A := (f.restrictScalars ℝ).smulRight (1 : Obs d L)
  let B := (g.restrictScalars ℝ).smulRight (1 : Obs d L)
  have h (t : ℝ) : A (F t) = B (G t) + a • 1 := by
    change f (F t) • (1 : Obs d L) = g (G t) • 1 + _
    rw [he,add_smul]
  have hx := congrArg (coefficients c) (funext h)
  rw [coefficients_map c hF,coefficients_add c (smooth_linear B hG) contDiff_const,
    coefficients_map c hG B,coefficients_const] at hx
  have hz := congrArg f hx
  change f (f (coefficients c F) • 1) = f (g (coefficients c G) • 1 + c 0 • (a • 1)) at hz
  simpa only [← Complex.coe_smul,map_add,map_smul,h₁,smul_eq_mul,mul_one] using hz

lemma far_trace (hi : ∀ w, rotationZero f (V.act w)) (h₁ : f 1 = 1)
    (c : Flows) (q : One d) :
    f (far Q L c q) = (c 0:ℂ) * ntr q := by
  have ht (t : ℝ) : f (brought Q L t (loc 0 q)) = ntr q :=
    invariant_single (f.comp (brought Q L t)) (brought_zero Q f hi t)
      (by rw [LinearMap.comp_apply,brought_one,h₁]) q
  have hh := scalar_jet f (smooth_carry Q (plain L) (f:=fun _ => loc 0 q) contDiff_const)
    (show Smooth (fun _ : ℝ => (0 : Obs d L)) from contDiff_const) 0 (a:=ntr q)
      (fun t => by rw [LinearMap.zero_apply,zero_add]; exact ht t) h₁ c
  rwa [LinearMap.zero_apply,zero_add] at hh

lemma far_ward (hi : ∀ w, rotationZero f (V.act w)) (h₁ : f 1 = 1)
    (hL : width c + 2 ≤ L) :
    let q := V.act v
    f (spinDeriv (far Q L c q) (ordered V q L)) =
      (G.Cadj:ℂ) * (f (far Q L c q * charge q) - (c 0:ℂ)*ntr (q*q)) := by
  intro q
  let A := f.comp (LinearMap.mulRight ℂ (charge q : Obs d L))
  let B := -(G.Cadj:ℂ) • A
  have he (t : ℝ) : f (brought Q L t (spinDeriv (loc 0 q) (ordered V q L))) =
      B (brought Q L t (loc 0 q)) + (G.Cadj:ℂ)*ntr (q*q) := by
    simp only [B,A,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
      smul_eq_mul,q]
    rw [evaluate_brought Q v f hi h₁ (by omega) t]
    ring
  have hy := scalar_jet f (smooth_carry Q (plain L)
    (f:=fun _ => spinDeriv (loc 0 q) (ordered V q L)) contDiff_const)
    (smooth_carry Q (plain L) (f:=fun _ => loc 0 q) contDiff_const) B he h₁ c
  simp only [B,A,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.mulRight_apply,
    smul_eq_mul,q] at hy
  simp only [q,far_commutator Q v hL,map_neg]
  rw [show (fun t => brought Q L t (spinDeriv (loc 0 (V.act v))
      (ordered V (V.act v) L))) = carry Q (plain L) (fun _ =>
      spinDeriv (loc 0 (V.act v)) (ordered V (V.act v) L)) from rfl,hy,far]
  ring

end Kpz.ThermalPressure
