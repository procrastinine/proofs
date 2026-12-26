import Kpz.YangianCorrected.RotorSpin
import Kpz.YangianCorrected.RegisterPencil

/-!
# The fused matrix of a doublet

The formal matrix between a register and a doublet at rapidity u is a scalar
series times a polynomial of degree one. The two satisfy the same linear
equations, and their quotient commutes with the register and the doublet.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalVertex
open Complex
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
open Fundamental Fundamental.Braid Symmetric Axis Rotor
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Rotor

/-- The derivative of the gate at zero rapidity parameter. -/
def direction (s : ℕ) (u : ℂ) : Block (Mat (SymIdx 2 s)) :=
  ((s:ℂ)⁻¹*I)•(((u+1)/2)•1+pauli (Symmetric.spin s))

/-- The same matrix in terms of the raising and lowering operators. -/
def ladder {A : Type*} [Ring A] [Algebra ℂ A] (g : Triple A) : Block A :=
  !![(2:ℂ)⁻¹•g h,g f;g e,-((2:ℂ)⁻¹•g h)]

theorem pauli_cartesian {A : Type*} [Ring A] [Algebra ℂ A] (g : Triple A) :
    pauli (cartesian g) = ladder g := by
  have h₁ : (I*((2:ℂ)⁻¹*I)) = -(2:ℂ)⁻¹ := by
    rw [mul_left_comm,I_mul_I]
    ring
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [pauli,ladder,cartesian,axes,smul_smul,h₁] <;> module

section Ladder
variable {A : Type*} [Ring A] [Algebra ℂ A] {g : Triple A} (hg : Spin g)
include hg

theorem twist_ladder (i : Axis) : twist (Fundamental.lift g) T i = ⁅Fundamental.lift g i,ladder g⁆ := by
  have hd (x y : A) : ⁅x,(2:ℂ)⁻¹•y⁆ = (2:ℂ)⁻¹•⁅x,y⁆ := lie_smul _ _ _
  have ht (x : A) : (2:ℂ)⁻¹•(2*x) = x := by
    rw [two_mul,← two_smul ℂ,smul_smul]
    norm_num
  have hb (x : A) : ⁅Fundamental.scalar x,ladder g⁆ =
      !![⁅x,(2:ℂ)⁻¹•g h⁆,⁅x,g f⁆;⁅x,g e⁆,-⁅x,(2:ℂ)⁻¹•g h⁆] := by
    rw [Ring.lie_def]
    ext a b : 1
    rw [Matrix.sub_apply,scalar_mul,mul_scalar,← Ring.lie_def]
    fin_cases a <;> fin_cases b <;> simp [ladder]
  change _ = ⁅Fundamental.scalar (g i),ladder g⁆
  rw [hb,hd]
  cases i <;> ext a b : 1 <;> fin_cases a <;> fin_cases b <;>
    simp [twist,Fundamental.lift,Fundamental.scalar,T,hg.ee,hg.ef,hg.eh,hg.fe,hg.ff,hg.fh,hg.he,hg.hf,hg.hh,
      smul_neg,ht,two_mul] <;> module

theorem spin_ladder (i : Axis) : ⁅(T i : Block A),ladder g⁆ = -⁅Fundamental.lift g i,ladder g⁆ := by
  rw [← twist_ladder hg]
  cases i <;> ext a b : 1 <;> fin_cases a <;> fin_cases b <;>
    simp [Ring.lie_def,ladder,Matrix.mul_apply,Fin.sum_univ_two,twist,Fundamental.lift,Fundamental.scalar,T,
      two_mul] <;> module

end Ladder

theorem pauli_spin (s : ℕ) : pauli (Symmetric.spin s) = ladder (generators (symRep 2 s)) :=
  pauli_cartesian _

section Abstract
variable {B : Type*} [Ring B] [Algebra ℂ B] {x t y w : B} {c : ℂ}

private theorem first_order {ε κ : ℂ} (h : κ*ε = -2) (r : ℂ) :
    (κ•x)*(ε•(r•1+y))-(ε•(r•1+y))*(κ•x) = -((2:ℂ)•(x*y-y*x)) := by
  simp only [smul_mul_assoc,mul_smul_comm,mul_add,add_mul,mul_one,one_mul]
  linear_combination (norm := module) h•(x*y-y*x)

private theorem second_order (h : t*y-y*t = -w) (hq : y*y = c•1-y) (ε u : ℂ) :
    (u•t+w)*(ε•(((u+1)/2)•1+y)) = (ε•(((u+1)/2)•1+y))*(u•t-w) := by
  have e' : t*(y*y)-(y*y)*t = -(t*y-y*t) := by
    rw [hq,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    abel
  have h₂ : w*y+y*w = -w := by
    have e : w = -(t*y-y*t) := by rw [h,neg_neg]
    rw [e]
    linear_combination (norm := noncomm_ring) -e'
  simp only [smul_mul_assoc,mul_smul_comm]
  congr 1
  simp only [mul_add,add_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
  linear_combination (norm := module) u•h+h₂

private theorem invariant_order (h : t*y-y*t = -(x*y-y*x)) (ε r : ℂ) :
    Commute (x+t) (ε•(r•1+y)) := by
  refine Commute.smul_right (Commute.add_right ((Commute.one_right _).smul_right _) ?_) _
  change _*_ = _*_
  rw [add_mul,mul_add]
  linear_combination (norm := abel) h

/-- The equation for a polynomial of degree one. -/
theorem linear_swap {B : Type} [Ring B] {a b d e : B} (h₁ : a*e-e*a = d-b) (h₂ : b*e = e*d) :
    pencil a b*(1+PowerSeries.X*PowerSeries.C e) = (1+PowerSeries.X*PowerSeries.C e)*pencil a d := by
  have hx (z : PowerSeries B) : z*PowerSeries.X = PowerSeries.X*z := PowerSeries.X_mul.symm
  have c₁ := congrArg PowerSeries.C h₁
  have c₂ := congrArg PowerSeries.C h₂
  simp only [map_sub,map_mul] at c₁ c₂
  rw [pencil,pencil]
  have e₁ : PowerSeries.C a*(PowerSeries.X*PowerSeries.C e) =
      PowerSeries.X*(PowerSeries.C a*PowerSeries.C e) := by rw [← mul_assoc,hx,mul_assoc]
  have e₂ : PowerSeries.X*PowerSeries.C b*(PowerSeries.X*PowerSeries.C e) =
      PowerSeries.X*(PowerSeries.X*(PowerSeries.C b*PowerSeries.C e)) := by
    rw [mul_assoc,← mul_assoc (PowerSeries.C b),hx (PowerSeries.C b),mul_assoc PowerSeries.X]
  have e₃ : PowerSeries.X*PowerSeries.C e*(PowerSeries.X*PowerSeries.C d) =
      PowerSeries.X*(PowerSeries.X*(PowerSeries.C e*PowerSeries.C d)) := by
    rw [mul_assoc,← mul_assoc (PowerSeries.C e),hx (PowerSeries.C e),mul_assoc PowerSeries.X]
  simp only [add_mul,mul_add,mul_one,one_mul,e₁,e₂,e₃,mul_assoc PowerSeries.X (PowerSeries.C e) (PowerSeries.C a),c₂]
  linear_combination (norm := (simp only [mul_sub]; abel)) PowerSeries.X*c₁

end Abstract

/-- The gate as a polynomial of degree one in the rapidity parameter. -/
def line (s : ℕ) (u : ℂ) : PowerSeries (Block (Mat (SymIdx 2 s))) :=
  1+PowerSeries.X*PowerSeries.C (direction s u)

/-- The gate satisfies the linear equations of the fused matrix. -/
theorem line_sends (s : ℕ) (u : ℂ) (hs : 0 < s) : Sends (Fundamental.lift (generators (symRep 2 s))+T)
    (Braid.slope s•Fundamental.lift (generators (symRep 2 s)))
    (u•T+twist (Fundamental.lift (generators (symRep 2 s))) T)
    (u•T-twist (Fundamental.lift (generators (symRep 2 s))) T) (line s u) where
  unit := by simp [line]
  stable i := by
    have h₁ := spin_ladder (generators_spin (symRep 2 s)) i
    rw [← pauli_spin,Ring.lie_def,Ring.lie_def] at h₁
    exact (Commute.one_right _).add_right ((PowerSeries.commute_X _).mul_right
      ((invariant_order h₁ _ _).map PowerSeries.C))
  swap i := by
    have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hg := generators_spin (symRep 2 s)
    have h₁ := spin_ladder hg i
    rw [← twist_ladder hg,← pauli_spin,Ring.lie_def] at h₁
    have h : Braid.slope s*((s:ℂ)⁻¹*I) = -2 := by
      rw [Braid.slope]
      field_simp
      simp
    refine linear_swap ?_ (second_order h₁ (gate_square s) _ u)
    refine (first_order h _).trans ?_
    rw [← Ring.lie_def,pauli_spin,← twist_ladder hg,Pi.add_apply,Pi.sub_apply]
    module

theorem scalar_of_spin {A : Type*} [Ring A] {Y : Block A} (h : ∀ i, Commute (T i) Y) :
    Y = Fundamental.scalar (Y 0 0) := by
  have he := congrFun (congrFun (h .e).eq 0) 0
  have he' := congrFun (congrFun (h .e).eq 0) 1
  have hf := congrFun (congrFun (h .f).eq 0) 0
  simp only [T,Matrix.mul_apply,Fin.sum_univ_two] at he he' hf
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp_all [Fundamental.scalar]

/-- Only numbers commute with the register and with the doublet. -/
theorem number_of_commute (s : ℕ) {Y : Block (Mat (SymIdx 2 s))}
    (h₁ : ∀ i, Commute (Fundamental.lift (generators (symRep 2 s)) i) Y) (h₂ : ∀ i, Commute (T i) Y) :
    ∃ z : ℂ, Y = z•1 := by
  have hs := scalar_of_spin h₂
  have hc (i : Axis) : Y 0 0*generators (symRep 2 s) i = generators (symRep 2 s) i*Y 0 0 := by
    have h := congrFun (congrFun (h₁ i).eq 0) 0
    rw [Fundamental.lift,scalar_mul,mul_scalar] at h
    exact h.symm
  have ht : (symRep 2 s).g 0 0+(symRep 2 s).g 1 1 = (s:ℂ)•1 := by
    have h := (symRep 2 s).tr
    rwa [Fin.sum_univ_two] at h
  have hh := hc .h
  have ht' : Y 0 0*((symRep 2 s).g 0 0+(symRep 2 s).g 1 1) =
      ((symRep 2 s).g 0 0+(symRep 2 s).g 1 1)*Y 0 0 := by
    rw [ht,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  simp only [generators,mul_sub,sub_mul,mul_add,add_mul] at hh ht'
  have h₀ : Y 0 0*(symRep 2 s).g 0 0 = (symRep 2 s).g 0 0*Y 0 0 := by
    linear_combination (norm := module) (2:ℂ)⁻¹•(hh+ht')
  have h₃ : Y 0 0*(symRep 2 s).g 1 1 = (symRep 2 s).g 1 1*Y 0 0 := by
    linear_combination (norm := module) (2:ℂ)⁻¹•(ht'-hh)
  obtain ⟨z,hz⟩ := symRep_commutant le_rfl s (Y 0 0) (by
    intro a b
    fin_cases a <;> fin_cases b
    · exact h₀
    · exact hc .e
    · exact hc .f
    · exact h₃)
  refine ⟨z,?_⟩
  rw [hs,hz]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Fundamental.scalar]

section Inverse
variable {B : Type*} [Ring B] (e : B)

theorem line_right : (1+PowerSeries.X*PowerSeries.C e)*PowerSeries.mk (fun n => (-e)^n) = 1 := by
  ext n
  rw [add_mul,one_mul,mul_assoc,map_add]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul,pow_succ',PowerSeries.coeff_one]

theorem line_left : PowerSeries.mk (fun n => (-e)^n)*(1+PowerSeries.X*PowerSeries.C e) = 1 := by
  ext n
  rw [mul_add,mul_one,← mul_assoc,← PowerSeries.X_mul,mul_assoc,map_add]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul,pow_succ,PowerSeries.coeff_one]

end Inverse

/-- Two solutions of the linear equations differ by a scalar series. -/
theorem _root_.Kpz.Yangian.Corrected.Fundamental.Braid.Sends.scalar {B : Type} [Ring B] [Algebra ℂ B]
    {S L U V : Triple B} {P Q R : PowerSeries B} (hP : Sends S L U V P) (hQ : Sends S L U V Q)
    (h₁ : Q*R = 1) (h₂ : R*Q = 1)
    (hn : ∀ Y : B, (∀ i, Commute (L i) Y) → (∀ i, Commute (S i) Y) → ∃ z : ℂ, Y = z•1) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ P = Q*PowerSeries.mk fun n => c n•1 := by
  let F := R*P
  have hF : P = Q*F := by rw [← mul_assoc,h₁,one_mul]
  have hc (i : Axis) : pencil (L i) (V i)*F = F*pencil (L i) (V i) := by
    have h := hP.swap i
    rw [hF,← mul_assoc,hQ.swap i,mul_assoc,mul_assoc] at h
    have h' := congrArg (R*·) h
    simpa only [← mul_assoc,h₂,one_mul] using h'
  have hs : Stable S F := by
    intro i
    have hR : Commute (PowerSeries.C (S i)) R := by
      have h := congrArg (fun z => R*z*R) (hQ.stable i).eq
      simp only [mul_assoc,h₁,mul_one] at h
      rw [← mul_assoc R Q,h₂,one_mul] at h
      exact h.symm
    exact hR.mul_right (hP.stable i)
  have h₀ : PowerSeries.coeff 0 F = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hF
    have e := hQ.unit
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at e
    rw [hP.unit,PowerSeries.coeff_zero_eq_constantCoeff,map_mul,e,one_mul] at h
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact h.symm
  have hz (n : ℕ) : ∃ z : ℂ, PowerSeries.coeff n F = z•1 := by
    induction n with
    | zero => exact ⟨1,by rw [h₀,one_smul]⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine hn _ (fun i => ?_) fun i => (stable_coeff hs (n+1) i).symm
      have h := pencil_coeff (hc i) n
      rw [hz,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,sub_self] at h
      exact sub_eq_zero.mp h
  choose c hc using hz
  refine ⟨fun n => if n = 0 then 1 else c n,rfl,?_⟩
  rw [hF]
  congr 1
  ext n : 1
  rw [PowerSeries.coeff_mk]
  change _ = (if n = 0 then (1:ℂ) else c n)•1
  split_ifs with h
  · rw [h,h₀,one_smul]
  · exact hc n

theorem exists_scalar {s : ℕ} (hs : 0 < s) (u : ℂ) {P : PowerSeries (Block (Mat (SymIdx 2 s)))}
    (hP : Sends (Fundamental.lift (generators (symRep 2 s))+T)
      (Braid.slope s•Fundamental.lift (generators (symRep 2 s)))
      (u•T+twist (Fundamental.lift (generators (symRep 2 s))) T)
      (u•T-twist (Fundamental.lift (generators (symRep 2 s))) T) P) :
    ∃ c : ℕ → ℂ, c 0 = 1 ∧ P = line s u*PowerSeries.mk fun n => c n•1 := by
  refine hP.scalar (line_sends s u hs) (line_right _) (line_left _) fun Y h₁ h₂ => ?_
  have h₃ (i : Axis) : Commute (Fundamental.lift (generators (symRep 2 s)) i) Y := by
    have h := (h₁ i).eq
    rw [Pi.smul_apply,smul_mul_assoc,mul_smul_comm] at h
    exact smul_right_injective _ (slope_ne hs) h
  refine number_of_commute s h₃ fun i => ?_
  have h := (h₂ i).sub_left (h₃ i)
  rwa [Pi.add_apply,add_sub_cancel_left] at h

end Rotor
end Kpz.Yangian.Corrected
