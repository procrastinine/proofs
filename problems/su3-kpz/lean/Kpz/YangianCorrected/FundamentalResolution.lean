import Kpz.YangianCorrected.Fundamental

/-!
# The leading rank-one Serre obstruction

Linearizing the cubic relation at a spectral shift in a doublet gives
a constraint on the first nonzero defect. Together with total spin
covariance and vanishing doublet trace it determines the correction
up to a scalar multiple of the auxiliary spin.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]


def mixed (R : Triple (Block A)) := ⁅T (A:=A) e,R f⁆ - ⁅T (A:=A) f,R e⁆

def leading (R : Triple (Block A)) := ⁅T (A:=A) h, R h - mixed R⁆

def charge (R : Triple (Block A)) := R h 0 0

variable {q : Triple A} {R : Triple (Block A)}

theorem last_diag (ht : ∀ a, tr (R a) = 0) (a : Axis) : R a 1 1 = -R a 0 0 := by
  exact eq_neg_of_add_eq_zero_right (ht a)

variable [Algebra ℂ A]

theorem twice_cancel {x y : A} (ht : 2*x = 2*y) : x = y := by
  have he : (2:ℂ) • x = (2:ℂ) • y := by simpa only [two_smul,← two_mul] using ht
  exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) he

theorem off_diagonal (ht : ∀ a, tr (R a) = 0) (hl : leading R = 0) :
    R h 0 1 = -(2*R f 0 0) ∧ R h 1 0 = -(2*R e 0 0) := by
  have hx := congrArg (fun X : Block A => X 0 1) hl
  have hy := congrArg (fun X : Block A => X 1 0) hl
  simp only [leading,mixed,h_lie,e_lie,f_lie,Matrix.sub_apply] at hx hy
  simp [last_diag ht,sub_eq_add_neg,two_mul] at hx hy
  constructor
  · apply twice_cancel
    rw [two_mul,two_mul,two_mul]
    linear_combination (norm := abel) hx
  · apply twice_cancel
    rw [two_mul,two_mul,two_mul]
    linear_combination (norm := abel) -hy

theorem nested_components (hr : Covariant (total q) R)
    (ht : ∀ a, tr (R a) = 0) (hl : leading R = 0) :
    R e 1 0 = 0 ∧ R f 0 1 = 0 ∧ R e 0 1 + R f 1 0 = 2 * charge R := by
  obtain ⟨hu,hv⟩ := off_diagonal ht hl
  have he := congrArg (fun X : Block A => X 0 0) hr.ee
  have hf := congrArg (fun X : Block A => X 0 0) hr.ff
  have ha := congrArg (fun X : Block A => X 1 0) hr.eh
  have hb := congrArg (fun X : Block A => X 0 1) hr.fh
  have hc := congrArg (fun X : Block A => X 1 0) hr.fh
  have hd := congrArg (fun X : Block A => X 0 0) hr.fe
  simp only [two_mul,Matrix.add_apply,Matrix.neg_apply,total_comm,e_lie,f_lie] at he hf ha hb hc hd
  simp [hu,hv,last_diag ht,two_mul,lie_add,lie_neg] at he hf ha hb hc hd
  refine ⟨twice_cancel ?_,twice_cancel ?_,twice_cancel ?_⟩
  · apply twice_cancel
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) 2*he + ha
  · apply twice_cancel
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) -2*hf - hb
  · unfold charge
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) -hc - 2*hd

theorem charge_spin (hr : Covariant (total q) R)
    (ht : ∀ a, tr (R a) = 0) (hl : leading R = 0) :
    ∀ i, ⁅q i,charge R⁆ = 0 := by
  obtain ⟨hu,hv⟩ := off_diagonal ht hl
  have he := congrArg (fun X : Block A => X 0 0) hr.eh
  have hf := congrArg (fun X : Block A => X 0 0) hr.fh
  have hh := congrArg (fun X : Block A => X 0 0) hr.hh
  simp only [two_mul,Matrix.add_apply,Matrix.neg_apply,total_comm,e_lie,f_lie,h_lie] at he hf hh
  simp [hu,hv,two_mul] at he hf hh
  intro i
  unfold charge
  cases i <;> assumption

def correction (R : Triple (Block A)) : Block A :=
  let v := (2:ℂ)⁻¹ • (R e 0 1 - charge R)
  !![v,R f 0 0;-R e 0 0,-v]

theorem correction_trace (R : Triple (Block A)) : tr (correction R) = 0 := by
  simp [correction,tr]

theorem resolve (hr : Covariant (total q) R) (ht : ∀ a, tr (R a) = 0)
    (hl : leading R = 0) :
    ∀ i, R i + ⁅T (A:=A) i, correction R⁆ = scale (charge R) i := by
  obtain ⟨hu,hv⟩ := off_diagonal ht hl
  obtain ⟨he,hf,hg⟩ := nested_components hr ht hl
  have hff : R f 1 0 = charge R + charge R - R e 0 1 := by
    rw [←two_mul,← hg]; abel
  intro a
  ext i j
  simp only [scale,Matrix.add_apply,scalar_mul]
  cases a <;> simp only [e_lie,f_lie,h_lie] <;>
    fin_cases i <;> fin_cases j <;>
    simp [correction,last_diag ht,hu,hv,he,hf,hff,T,two_mul,charge] <;>
    module

omit [Algebra ℂ A] in
theorem total_T (q : Triple A) : Covariant (total q) T := spin.enlarge (separate q).symm

omit [Algebra ℂ A] in
theorem covariant_left {X : Block A} (hu : Covariant (total q) R) (hx : Invariant q X) :
    Covariant (total q) (fun i => X * R i) := by
  constructor <;>
    simp only [lie_prod,hx _,zero_mul,zero_add,hu.ee,hu.ef,hu.eh,hu.fe,hu.ff,hu.fh,
      hu.he,hu.hf,hu.hh] <;> noncomm_ring

omit [Algebra ℂ A] in
theorem covariant_right {X : Block A} (hu : Covariant (total q) R) (hx : Invariant q X) :
    Covariant (total q) (fun i => R i * X) := by
  constructor <;>
    simp only [lie_prod,hx _,mul_zero,add_zero,hu.ee,hu.ef,hu.eh,hu.fe,hu.ff,hu.fh,
      hu.he,hu.hf,hu.hh] <;> noncomm_ring

omit [Algebra ℂ A] in
theorem covariant_sub {Y U : Triple A} (hy : Covariant q Y) (hu : Covariant q U) :
    Covariant q (fun i => Y i - U i) := by
  constructor <;>
    simp only [lie_sub,hy.ee,hy.ef,hy.eh,hy.fe,hy.ff,hy.fh,hy.he,hy.hf,hy.hh,
      hu.ee,hu.ef,hu.eh,hu.fe,hu.ff,hu.fh,hu.he,hu.hf,hu.hh] <;> noncomm_ring

theorem invariant_correction (hr : Covariant (total q) R) (ht : ∀ a, tr (R a) = 0)
    (hl : leading R = 0) : Invariant q (correction R) := by
  have hd : Covariant (total q) (scale (charge R)) :=
    covariant_left (total_T q) (invariant_scalar (charge_spin hr ht hl))
  have hd' : Covariant (total q) (fun i => ⁅T (A:=A) i,correction R⁆) := by
    have he : (fun i => ⁅T (A:=A) i,correction R⁆) = fun i => scale (charge R) i - R i := by
      ext i
      rw [← resolve hr ht hl i,add_sub_cancel_left]
    rw [he]
    exact covariant_sub hd hr
  have hp := total_T q
  intro i
  have he : ∀ a, ⁅T (A:=A) a, ⁅total q i,correction R⁆⁆ = 0 := by
    intro a
    rw [show ⁅T (A:=A) a, ⁅total q i,correction R⁆⁆ =
        ⁅total q i, ⁅T (A:=A) a,correction R⁆⁆ - ⁅⁅total q i,T (A:=A) a⁆,correction R⁆ by
      rw [lie_lie]; abel]
    cases i <;> cases a <;>
      simp only [two_mul,add_lie,neg_lie,zero_lie,hd'.ee,hd'.ef,hd'.eh,hd'.fe,hd'.ff,hd'.fh,hd'.he,hd'.hf,hd'.hh,
        hp.ee,hp.ef,hp.eh,hp.fe,hp.ff,hp.fh,hp.he,hp.hf,hp.hh] <;> noncomm_ring
  have ha := central he
  have hb := tr_total q (correction R) i
  rw [ha,trace_scalar,correction_trace,lie_zero] at hb
  have hc := twice_cancel (hb.trans (mul_zero _).symm)
  rw [ha,hc]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end Fundamental
end Kpz.Yangian.Corrected
