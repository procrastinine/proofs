import Kpz.Profile.WaveSegmentProduct

/-!
# The exponential moment along a finite rail
-/

noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


open Square Square.Rotation Groups


namespace Rail

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]
  {L : List ι} {i : ι} {U : Rotation.Group n} {A : Operator n} {z : ℂ} {s : ι → RowLabel} {b p t : ℝ}

variable {C : ℝ}

lemma patch_bound (hn : 1 < n) (j : Fin n) (U : Rotation.Group n)
    (ha : A.det ≠ 0) (hp : 0 ≤ p) {v r : ℝ}
    (hx : |p| *(4*(Square.Disk.angle v r z).re^2+|(Square.Disk.angle v r z).re|) ≤ 1)
    (hc : exponent j p (Square.Disk.direction v r z).re r ≤ C) :
    let f := fun P : Line n =>
      exp (p * growth U j (patch P.val (Square.Disk.angle v r z)*A))
    Integrable f (lineLaw n) ∧ (∫ P, f P ∂lineLaw n) ≤
      exp (p*growth U j A) * exp (C*(r^2/((n:ℝ)+1))) := by
  intro f
  let a := (Square.Disk.direction v r z).re
  have he : (Square.Disk.angle v r z).re = r*a := by
    rw [← Square.Disk.exact_angle,Complex.re_ofReal_mul]
  rw [he] at hx
  have ht : f =ᵐ[lineLaw n] fun P => exp (p*growth U j A) *
      exp (p*increment (r*a) (advance A U).val j P) := by
    filter_upwards [lineLaw_line] with P hP
    dsimp only [f]
    rw [growth_step _ _ ha hP,he,mul_add,exp_add]
  obtain ⟨hi,hb⟩ := exp_step hn j (unit (advance A U)) hp hx
  refine ⟨(hi.const_mul _).congr ht.symm,?_⟩
  rw [integral_congr_ae ht,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hc (by positivity)))) (exp_pos _).le

theorem path_bound (hn : 1 < n) (j : Fin n) (U : Rotation.Group n)
    (hp : 0 ≤ p) (hl : L.Nodup)
    (hx : ∀ i ∈ L, let x := (Square.Disk.angle ((s i).v-b) (s i).r z).re
                   |p| *(4*x^2+|x|) ≤ 1)
    (hc : ∀ i ∈ L, exponent j p (Square.Disk.direction ((s i).v-b) (s i).r z).re (s i).r ≤ C) :
    let f := fun a : ι → Line n => exp (p * growth U j (path s b L a z))
    Integrable f (ArrayLaw n ι) ∧ (∫ a, f a ∂ArrayLaw n ι) ≤ exp (C*duration n s L) := by
  induction L with
  | nil =>
    simp [path,growth_one,duration]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hl
    obtain ⟨hi',he⟩ := ih hL (fun a h => hx a (List.mem_cons_of_mem i h))
      (fun a h => hc a (List.mem_cons_of_mem i h))
    let f := fun a : ι → Line n => path s b L a z
    let X := Square.Disk.angle ((s i).v-b) (s i).r z
    let g := fun x : Operator n × Line n => exp (p * growth U j (patch x.2.val X*x.1))
    have hm : Measurable g := by
      have ht : Continuous (fun x : Operator n × Line n => patch x.2.val X * x.1) := by
        unfold patch
        fun_prop
      exact (measurable_const.mul (growth_measurable U j (fun a b =>
        (ht.matrix_elem a b).measurable))).exp
    have hf : Measurable f := (show Continuous f from Rail.continuous).measurable
    obtain ⟨hj,hb⟩ := independent_step (f := f) (g := g) hi hf (fun _ _ h => path_local _ _ h) hm
      (fun _ _ => (exp_pos _).le) (hi'.mul_const (exp (C*((s i).r^2/((n:ℝ)+1)))))
      (fun a => patch_bound hn j U (path_det (L := L) (s := s) (b := b) a z) hp (hx i (by simp)) (hc i (by simp)))
    refine ⟨hj,hb.trans ?_⟩
    rw [integral_mul_const]
    change _ ≤ exp (C*((s i).r^2/((n:ℝ)+1)+duration n s L))
    rw [mul_add,exp_add,mul_comm (exp _)]
    exact mul_le_mul_of_nonneg_right he (exp_pos _).le

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
