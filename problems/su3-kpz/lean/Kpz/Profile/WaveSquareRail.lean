import Kpz.Profile.WaveSquareWordLimit
import Kpz.Profile.WaveSquareDiskDirection

/-!
# Analytic rails in a disk about a real rapidity

A row may be evaluated in the local coordinate of either incoming
edge. The direction estimate gives a uniform bound on every even
moment of each entry, with no dependence on the number of labels.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Rail

open Square

variable {ι : Type} {n : ℕ} {s : ι → RowLabel} {b R : ℝ} {L : List ι}

/-- The local coordinate z of an edge with rapidity b is the
global coordinate w divided by 1+bw. -/
def path (s : ι → RowLabel) (b : ℝ) (L : List ι) (p : ι → Plane (Fin n)) (z : ℂ) :=
  (L.map fun i => patch (p i).val (Disk.angle ((s i).v-b) (s i).r z)).prod

def radius (s : ι → RowLabel) (b R : ℝ) (L : List ι) : Prop :=
  ∀ i ∈ L, Disk.Fits R ((s i).v-b) (s i).r

lemma zero (p : ι → Plane (Fin n)) : path s b L p 0 = 1 := by
  simp [path,Disk.angle,Disk.ratio,Disk.vector,patch]

lemma centered {z : ℂ} {R : ℝ} (h : ∀ i, Small R (s i)) (p : ι → Plane (Fin n)) :
    path s 0 L p (R*z) = rail h L p z := by
  have he (i : ι) : Disk.angle ((s i).v-0) (s i).r (R*z) =
      (Argument.rational R (s i) (h i)).value z := by
    have hu : (s i).r * Disk.vector ((s i).v-0) (R*z) = halfShift R (s i) z := by
      unfold Disk.vector halfShift
      push_cast
      rw [sub_zero]
      ring
    rw [Disk.angle,hu]
    rfl
  simp only [path,rail,he]

lemma continuous {z : ℂ} :
    Continuous (fun p : ι → Plane (Fin n) => path s b L p z) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    apply Continuous.mul _ ih
    change Continuous (fun p : ι → Plane (Fin n) =>
      patch (p i).val (Disk.angle ((s i).v-b) (s i).r z))
    unfold patch
    have hp : Continuous (fun p : ι → Plane (Fin n) => p i) := continuous_apply i
    have hu (w : ℂ) : Continuous (fun _ : ι → Plane (Fin n) => w) := continuous_const
    exact (hu _).smul (continuous_const.add ((hu _).smul hp.subtype_val))

lemma regular (h : radius s b R L) (p : ι → Plane (Fin n)) {z : ℂ} (hz : ‖z‖ ≤ R)
    (i j : Fin n) : DifferentiableAt ℂ (fun t => path s b L p t i j) z := by
  induction L generalizing i with
  | nil => exact differentiableAt_const _
  | cons a L ih =>
    have ht := (h a (by simp)).analytic hz
    have hL : radius s b R L := fun l hl => h l (List.mem_cons_of_mem a hl)
    change DifferentiableAt ℂ (fun t =>
      (patch (p a).val (Disk.angle ((s a).v-b) (s a).r t) * path s b L p t) i j) z
    simp only [Matrix.mul_apply,patch,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    exact DifferentiableAt.fun_sum fun k _ =>
      ((ht.neg.div_const (n:ℂ)).cexp.mul
        ((ht.cexp.sub_const 1).mul_const ((p a).val i k) |>.const_add
          ((1:SquareMatrix n) i k))).mul (ih hL k)

lemma path_single (p : ι → Plane (Fin n)) (z : ℂ) :
    path s b L p z = Word.single L (fun i => (s i).r)
      (fun i => Disk.direction ((s i).v-b) (s i).r z) p := by
  simp only [path,Word.single,Disk.exact_angle]

lemma time (n : ℕ) (s : ι → RowLabel) (L : List ι) :
    Square.Increments.elapsed L (fun i => (s i).r^2) = ((n:ℝ)+1)*duration n s L := by
  induction L with
  | nil => simp [Square.Increments.elapsed,duration]
  | cons a L ih =>
    unfold Square.Increments.elapsed duration at *
    simp only [List.map_cons,List.sum_cons,mul_add,ih,mul_div_cancel₀ _ (show
      (n:ℝ) + 1 ≠ 0 by positivity)]

theorem entry_bound_le (n : ℕ) [NeZero n] (m : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ι → RowLabel} {b : ℝ} {L : List ι} {R' : ℝ},
      L.Nodup → (∀ i ∈ L, (s i).r ≤ 1) → radius s b R' L → R' ≤ R →
      ∀ z : ℂ, ‖z‖ ≤ R' → ∀ i j : Fin n,
        (∫ p, ‖path s b L p z i j‖^(2*m) ∂ArrayLaw n ι) ≤ Real.exp (C*duration n s L) := by
  obtain ⟨C,hC,h⟩ := Word.even_bound n m (4*R)
  refine ⟨C*((n:ℝ)+1),by positivity,?_⟩
  intro ι _ s b L R' hl hr hd hR z hz i j
  have h₁ (k) (hk : k ∈ L) : |(s k).r| ≤ 1 := by
    rw [abs_of_pos (s k).positive]
    exact hr k hk
  have hb := h hl (fun k => (s k).r) h₁
    (fun k => Disk.direction ((s k).v-b) (s k).r z) (fun k hk => ((hd k hk).bound hz).trans
      (mul_le_mul_of_nonneg_left hR (by norm_num))) i j
  rw [time n s L,← mul_assoc] at hb
  simp_rw [path_single]
  exact hb

theorem entry_bound (n : ℕ) [NeZero n] (m : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {s : ι → RowLabel} {b : ℝ} {L : List ι},
      L.Nodup → (∀ i ∈ L, (s i).r ≤ 1) → radius s b R L →
      ∀ z : ℂ, ‖z‖ ≤ R → ∀ i j : Fin n,
        (∫ p, ‖path s b L p z i j‖^(2*m) ∂ArrayLaw n ι) ≤ Real.exp (C*duration n s L) := by
  obtain ⟨C,hC,h⟩ := entry_bound_le n m R
  exact ⟨C,hC,fun hL h₁ h₂ => h hL h₁ h₂ le_rfl⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Rail
