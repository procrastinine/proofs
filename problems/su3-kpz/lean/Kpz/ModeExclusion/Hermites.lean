import Kpz.ModeExclusion.Spatial

/-!
# The fourth cumulant and its three centered block observables

The degree-one, degree-two and degree-three Hermite polynomials of a
Gaussian block all have finite variance and vanish in mean. In a
fourth cumulant the terms with these observables are cross covariances.
A remaining square has favorable sign, so the spatial estimate needs
no uniform bound on the decay rate of a moving mode.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r M : ℝ} {f : ℝ → ℝ}

structure Triple (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (r M : ℝ) where
  Z : ℝ → H
  Q : ℝ → H
  U : ℝ → H
  first : WhiteBlock Z r M
  second : WhiteBlock Q r M
  third : WhiteBlock U r M

def Components (f : ℝ → ℝ) (A B : Triple H r M) : Prop :=
  ∀ x y, f (x-y) = 6 * ⟪A.Q x,B.Q y⟫ - 4 * ⟪A.U x,B.Z y⟫ -
    4 * ⟪A.Z x,B.U y⟫ - 12 * ⟪A.Z x,B.Z y⟫ ^ 2

namespace Components
variable {A B : Triple H r M} (h : Components f A B)
include h

theorem continuous : Continuous f := by
  have he := fun x => h x 0
  simp only [sub_zero] at he
  rw [funext he]
  have := A.first.continuous
  have := A.second.continuous
  have := A.third.continuous
  fun_prop

theorem bound (x : ℝ) : |f x| ≤ 14 * M + 12 * M^2 := by
  have he := h x 0
  rw [sub_zero] at he
  have hs : ⟪A.Z x,B.Z 0⟫ ^ 2 ≤ M^2 :=
    sq_le_sq.mpr ((A.first.cross B.first _ _).trans (le_abs_self _))
  obtain ⟨a,b⟩ := abs_le.mp (A.second.cross B.second x 0)
  obtain ⟨c,d⟩ := abs_le.mp (A.third.cross B.first x 0)
  obtain ⟨e,g⟩ := abs_le.mp (A.first.cross B.third x 0)
  rw [he,abs_le]
  constructor <;> linarith [sq_nonneg ⟪A.Z x,B.Z 0⟫,sq_nonneg M]

theorem sample_upper [CompleteSpace H] (P : Pulse) (hr : 0 < r)
    (x : ℝ) {d : ℝ} (hd : 0 < d) :
    P.sample x d f ≤ 14 * M * P.K * r := by
  let q := Pulse.cross A.Q B.Q x d
  let u := Pulse.cross A.U B.Z x d
  let v := Pulse.cross A.Z B.U x d
  have hq : Integrable q (P.μ.prod P.μ) := P.integrable_cross A.second B.second x d
  have hu : Integrable u (P.μ.prod P.μ) := P.integrable_cross A.third B.first x d
  have hv : Integrable v (P.μ.prod P.μ) := P.integrable_cross A.first B.third x d
  have hf : Integrable (fun z => f (x + d*(z.1-z.2))) (P.μ.prod P.μ) := by
    refine Integrable.of_bound (h.continuous.comp
      (by fun_prop : Continuous fun z : ℝ × ℝ => x + d*(z.1-z.2))).aestronglyMeasurable
        (14*M + 12*M^2) ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact h.bound _
  have e (z : ℝ × ℝ) : f (x + d*(z.1-z.2)) ≤ 6*q z - 4*u z - 4*v z := by
    rw [show x+d*(z.1-z.2) = (x+d*z.1)-(0+d*z.2) by ring,h _ _]
    exact sub_le_self _ (by positivity)
  unfold Pulse.sample
  apply (mul_le_mul_of_nonneg_left (integral_mono hf
    (((hq.const_mul 6).sub' (hu.const_mul 4)).sub' (hv.const_mul 4)) e) hd.le).trans
  rw [integral_sub ((hq.const_mul 6).sub' (hu.const_mul 4)) (hv.const_mul 4),
    integral_sub (hq.const_mul 6) (hu.const_mul 4),
    integral_const_mul,integral_const_mul,integral_const_mul]
  have eq := (abs_le.mp (P.integrated_cross hr A.second B.second x hd)).2
  have eu := (abs_le.mp (P.integrated_cross hr A.third B.first x hd)).1
  have ev := (abs_le.mp (P.integrated_cross hr A.first B.third x hd)).1
  dsimp only [q,u,v]
  linarith

end Components

variable {ι : Type*} [Countable ι] [CompleteSpace H]
    {α w : ι → ℝ} {F : Kernel} {G : ι → Kernel}

/-- A diffuse lower signal excludes even a square-summable family
of components with a dense set of drifts. -/
theorem excludes_components (P : Pulse) (h : Persistent (P.signal F))
    (hr : 0 < r) (hM : 0 ≤ M) (hs : Summable fun i => α i ^ 2)
    (hc : ∀ i t, 0 < t → ∃ A B : Triple H r M, Components (G i t) A B)
    (hd : ∀ i, OffDrift (G i) (w i))
    (he : ∀ t x, 0 < t → HasSum (fun i => α i ^ 4 * G i t x) (F t x)) :
    False := by
  refine h.excludes (B:=fun i => P.signal (G i)) (w:=w) hs
    (C:=14*M*P.K*r) (by have := P.nonnegative; positivity) ?_
    (fun i => P.localizes (hd i)) (P.signal_sum hs (M:=14*M+12*M^2) ?_ ?_ he)
  · intro i n j t ht
    obtain ⟨A,B,e⟩ := hc i t ht
    exact e.sample_upper P hr _ (mul_pos ht (radius_pos j.pos))
  · intro i t ht
    obtain ⟨A,B,e⟩ := hc i t ht
    exact e.continuous.measurable
  · intro i t x ht
    obtain ⟨A,B,e⟩ := hc i t ht
    exact e.bound x

end Kpz.ModeExclusion
