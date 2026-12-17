import Kpz.ThermalHierarchy.Partition
import Kpz.ThermalHierarchy.Potential

/-!
# Convexity from the redistribution of auxiliary spins

Use two intervals with m and n additional spins per site. Moving all
additional spins into the first interval preserves the partition
function. The excess pressure per additional spin is therefore convex,
even though it is written as a difference of pressures. In the limit of
large rapidity it is a sum of products of boundary responses. Taking
the field to zero then recovers the static cut covariance.
-/

noncomputable section

open Matrix Filter Topology Set Kpz.ThermalState

namespace Kpz.ThermalHierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pointwise limits suffice. No uniform control over the number of
additional factors per cell or the rapidity is needed. -/
theorem convex_limit {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → E → ℝ} {g : E → ℝ}
    (hc : ∀ᶠ n in l, ConvexOn ℝ univ (f n))
    (ht : ∀ x, Tendsto (fun n => f n x) l (𝓝 (g x))) :
    ConvexOn ℝ univ g := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  refine le_of_tendsto_of_tendsto (ht _) (((ht x).const_mul a).add ((ht y).const_mul b)) ?_
  filter_upwards [hc] with i hi
  exact hi.2 (mem_univ _) (mem_univ _) ha hb hab

/-- A finite cell system with an affine Hermitian Hamiltonian. -/
structure Cell (E : Type*) [AddCommGroup E] [Module ℝ E] where
  ι : Type
  [finite : Fintype ι]
  [eq : DecidableEq ι]
  [nonempty : Nonempty ι]
  H : E → Matrix ι ι ℂ
  hermitian : ∀ x, (H x)ᴴ = H x
  affine : ∀ x y (a b : ℝ), a+b = 1 → H (a • x + b • y) = a • H x + b • H y
  weight : ℝ
  nonneg : 0 ≤ weight
  offset : ℝ

attribute [instance] Cell.finite Cell.eq Cell.nonempty

def Cell.value (A : Cell E) (x : E) :=
  A.weight * (Real.log (partition (A.H x) 1).re - A.offset)

theorem Cell.convex (A : Cell E) : ConvexOn ℝ univ A.value :=
  finite_pressure A.H A.hermitian A.affine A.offset A.nonneg

/-- The two limits in the interval splitting argument, with the same
finite system before and after redistributing the extra registers.
The index N is the interval length. -/
structure Splitting (p : ℕ → E → ℝ) where
  cell : ℕ → ℕ → ℕ → Cell E
  move : ∀ m n N x, (cell m n N).value x = (cell (m+n) 0 N).value x
  limit : ∀ m n x, Tendsto (fun N => (cell m n N).value x) atTop (𝓝 (p m x + p n x))

namespace Splitting

variable {p : ℕ → E → ℝ} (S : Splitting p)
include S

theorem add (m n : ℕ) (x : E) : p m x + p n x = p (m+n) x + p 0 x := by
  have h := S.limit m n x
  simp only [S.move m n] at h
  exact tendsto_nhds_unique h (S.limit _ _ _)

theorem affine (m : ℕ) (x : E) : p m x = m * (p 1 x - p 0 x) + p 0 x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := S.add m 1 x
    rw [ih] at h
    push_cast
    linarith

/-- The limit in up:eq:3. -/
theorem normalized (x : E) :
    Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * p m x) atTop (𝓝 (p 1 x - p 0 x)) := by
  have hz : Tendsto (fun m : ℕ => (m:ℝ)⁻¹ * p 0 x) atTop (𝓝 0) :=
    by simpa only [Pi.inv_apply, zero_mul] using
      ((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.mul_const (p 0 x))
  have ht := hz.const_add (p 1 x - p 0 x)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h₀ : (n:ℝ) ≠ 0 := by positivity
  rw [S.affine n x,mul_add,← mul_assoc,inv_mul_cancel₀ h₀,one_mul]

theorem convex (m : ℕ) : ConvexOn ℝ univ (p m) := by
  have h := convex_limit (l := atTop) (f := fun N => (S.cell m m N).value)
    (g := fun x => p m x + p m x) (Eventually.of_forall (fun _ => Cell.convex _))
    (S.limit m m)
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hx := h.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hx ⊢
  linarith

theorem excess : ConvexOn ℝ univ (fun x => p 1 x - p 0 x) := by
  apply convex_limit (f := fun m : ℕ => fun x => (m:ℝ)⁻¹ * p m x) _ S.normalized
  exact Eventually.of_forall fun m => (S.convex m).smul (by positivity : 0 ≤ (m:ℝ)⁻¹)

end Splitting

end Kpz.ThermalHierarchy
