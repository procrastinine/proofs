import Kpz.ThermalRegister.SpinHighest

/-!
# Degree of the frame on the highest line

The degree operator measures the displacement along the grading
direction. Its first moment is fixed by the sector Casimir. A
square completion gives the lower bound on its second moment.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}

namespace Casimir

variable {e : Fin (Sec.k+1) → ℝ} {R : Gate α d}
  {J : Fin N → Matrix ι ι ℂ} {X : Matrix ι ι ℂ} {c : ℝ}

variable [Nonempty α] [NeZero d] {B : Rep S.𝔤 (Fin N)}

variable {s : ℝ} {x : Fin N → ℝ} {H : Matrix α α ℂ} {p : One N}

def degree (A : Rep S.𝔤 α) (s : ℝ) (x : Fin N → ℝ) :=
  ((s*(x ⬝ᵥ x):ℝ):ℂ) • (1:Matrix α α ℂ) - A.act x

def meanDegree (A : Rep S.𝔤 α) (s : ℝ) (x : Fin N → ℝ) (c : ℝ) :=
  s*(x ⬝ᵥ x)*(c/(2*(N*A.cT)))

lemma mass_line (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1))
    (h : WeightLine A s x H) :
    ∑ p : α × α, hn (Sec.P i (unit p) * H)^2 = intensity (A:=A) Sec i := by
  have ht := frame_one (A:=A) Sec i
  rw [frame_apply] at ht
  simp only [Matrix.mul_one] at ht
  rw [frame_energy,ht,smul_mul_assoc,Matrix.one_mul,ip_scale',ip_self,h.norm,mul_one]

lemma degree_mean (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (ha : 0 < N*A.cT) (i : Fin (Sec.k+1)) (h : WeightLine A s x H) :
    ∑ p : α × α, ip (Sec.P i (unit p)*H) (degree A s x * (Sec.P i (unit p)*H)) =
      intensity (A:=A) Sec i * meanDegree A s x (e i) := by
  have ht : ∑ p : α × α, ip (Sec.P i (unit p)*H) (degree A s x * (Sec.P i (unit p)*H)) =
      ip H (frame (Sec.P i) (degree A s x)*H) := by
    rw [frame_apply,Finset.sum_mul,ip_sum']
    exact sum_congr rfl fun p _ => by rw [ip_left]; simp only [Matrix.mul_assoc]
  rw [ht,degree,map_sub,map_smul,frame_one,frame_spin he ha,sub_mul,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,Matrix.one_mul,ip_sub',
    ip_scale',ip_scale',ip_scale',ip_self,h.norm,h.act,meanDegree]
  ring

lemma degree_jensen (he : ∀ i X, A.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X)
    (ha : 0 < N*A.cT) (i : Fin (Sec.k+1)) (h : WeightLine A s x H) :
    intensity (A:=A) Sec i * meanDegree A s x (e i)^2 ≤
      ∑ p : α × α, hn (degree A s x * (Sec.P i (unit p)*H))^2 := by
  let a := meanDegree A s x (e i)
  have ht (Y : Matrix α α ℂ) :
      2*a * ip Y (degree A s x * Y) - a^2 * hn Y^2 ≤ hn (degree A s x * Y)^2 := by
    have hh := sq_nonneg (hn ((a:ℂ) • Y - degree A s x * Y))
    rw [sq_sub,ip_scale,hn_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at hh
    linarith
  apply le_trans _ (sum_le_sum (s:=univ) (fun p _ => ht (Sec.P i (unit p)*H)))
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,mass_line Sec i h,
    degree_mean he ha i h]
  unfold a
  exact le_of_eq (by ring)

end Casimir

end Kpz.ThermalRegister
