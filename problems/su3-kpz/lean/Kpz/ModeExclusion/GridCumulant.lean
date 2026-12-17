import Kpz.ModeExclusion.Grid

/-!
# The fourth cumulant on disjoint blocks

The grid estimate is uniform over all transition laws, including
different drift velocities and different time or space scales.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A B : ℝ → H} {U : ℝ → H →ₗᵢ[ℝ] H} {r M : ℝ}

variable {f : ℝ → ℝ} {X Y : Triple H 1 M}

theorem Components.grid_eq (h : Components f X Y) (N : ℕ) :
    grid f N = 6*⟪pulse X.Q N,pulse Y.Q N⟫ -
      4*⟪pulse X.U N,pulse Y.Z N⟫ - 4*⟪pulse X.Z N,pulse Y.U N⟫ -
      12*squareGrid X.Z Y.Z N := by
  simp only [grid,h _ _,pulse_pair,squareGrid,sum_sub_distrib,← mul_sum]
  ring

lemma pulse_bound (ha : WhiteBlock A 1 M) (hb : WhiteBlock B 1 M) (N : ℕ) :
    |⟪pulse A N,pulse B N⟫| ≤ M := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  nlinarith [pulse_norm ha N,pulse_norm hb N,sq_nonneg (‖pulse A N‖-‖pulse B N‖)]

theorem Components.grid_bound (h : Components f X Y) (N : ℕ) :
    |grid f N| ≤ 14*M + 12*M^2 := by
  rw [h.grid_eq,abs_le]
  have h₁ := abs_le.mp (pulse_bound X.second Y.second N)
  have h₂ := abs_le.mp (pulse_bound X.third Y.first N)
  have h₃ := abs_le.mp (pulse_bound X.first Y.third N)
  have h₄ := squareGrid_bound X.first Y.first N
  have h₅ := squareGrid_nonneg X.Z Y.Z N
  constructor <;> linarith [sq_nonneg M]

theorem grid_additive {ι : Type*} {G : ι → Kernel} {F : Kernel} {t : ℝ}
    {α : ι → ℝ} (h : ∀ x, HasSum (fun i => α i ^ 4 * G i t x) (F t x)) (N : ℕ) :
    HasSum (fun i => α i ^ 4 * grid (G i t) N) (grid (F t) N) := by
  have h₁ (k : ℕ) := hasSum_sum (s:=range N) (fun j _ => h ((k:ℝ)-j))
  have h₂ := hasSum_sum (s:=range N) (fun k _ => h₁ k)
  simpa only [grid,← mul_sum,mul_div_assoc] using h₂.div_const (N:ℝ)

lemma pulse_iso (V : H →ₗᵢ[ℝ] H) (A : ℝ → H) (N : ℕ) :
    pulse (fun x => V (A x)) N = V (pulse A N) := by
  simp [pulse,map_sum]

def pairGrid (U : ℝ → H →ₗᵢ[ℝ] H) (A B : ℝ → H) (t : ℝ) (N : ℕ) : ℝ :=
  ⟪U t (pulse A N), U 0 (pulse B N)⟫

theorem Homogeneous.pulse (h : Homogeneous U A B) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (N : ℕ) : ⟪U (s+t) (pulse A N),U s (pulse B N)⟫ = pairGrid U A B t N := by
  have e (i j : ℕ) : ⟪U (s+t) (A i),U s (B j)⟫ = ⟪U t (A i),U 0 (B j)⟫ := by
    rw [h s t hs ht]
    simpa only [zero_add] using (h 0 t le_rfl ht i j).symm
  simp only [pairGrid,← pulse_iso,pulse_pair,e]

def squareGridAt (U : ℝ → H →ₗᵢ[ℝ] H) (A : ℝ → H) (t : ℝ) (N : ℕ) :=
  squareGrid (fun x => U t (A x)) (fun x => U 0 (A x)) N

theorem BlockField.grid_eq {F : Kernel} (h : BlockField U X F) {t : ℝ}
    (ht : 0 < t) (N : ℕ) :
    grid (F t) N = 6*pairGrid U X.Q X.Q t N -
      4*pairGrid U X.U X.Z t N - 4*pairGrid U X.Z X.U t N -
      12*squareGridAt U X.Z t N := by
  have e (A B : ℝ → H) (hc : Homogeneous U A B) (x y : ℝ) :
      correlation U A B t (x-y) = ⟪U t (A x),U 0 (B y)⟫ := by
    simpa only [zero_add] using (hc 0 t le_rfl ht.le x y).symm
  simp only [pairGrid,← pulse_iso,pulse_pair,grid,h.expansion _ ht,
    e _ _ h.second,e _ _ h.first,e _ _ h.left,e _ _ h.right,
    squareGridAt,squareGrid,sum_sub_distrib,← mul_sum]
  ring

end Kpz.ModeExclusion
