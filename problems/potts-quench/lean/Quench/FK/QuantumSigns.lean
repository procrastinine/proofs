module

public import Quench.FK.Filters
public import Quench.FK.Open

/-!
# Quantum correlation signs at all imaginary-time separations

For a finite critical ring the exchange and the opposite transverse
measurement have nonnegative connected correlations, for arbitrary
positions and arbitrary positive imaginary-time intervals. Positive
linear combinations and additive centering are allowed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Potts Filter Topology

section

variable {X α : Type*} [Fintype X] [DecidableEq X]
  {l : Filter α} {A B : α → Matrix X X ℝ} {L R : Matrix X X ℝ}

omit [DecidableEq X] in
theorem bracket_limit (hA : Tendsto A l (𝓝 L)) (hB : Tendsto B l (𝓝 R))
    (F G : Matrix X X ℝ) :
    Tendsto (fun a => bracket (A a) (B a) F G) l (𝓝 (bracket L R F G)) :=
  Heat.trace_limit (((hA.mul_const F).mul hB).mul_const G)

theorem fluctuation_limit (hA : Tendsto A l (𝓝 L)) (hB : Tendsto B l (𝓝 R))
    (F G : Matrix X X ℝ) :
    Tendsto (fun a => fluctuation (A a) (B a) F G) l (𝓝 (fluctuation L R F G)) :=
  ((bracket_limit hA hB F G).mul (bracket_limit hA hB 1 1)).sub
    ((bracket_limit hA hB F 1).mul (bracket_limit hA hB 1 G))

theorem fluctuation_scale (L R F G : Matrix X X ℝ) (d e : ℝ) :
    fluctuation (d • L) (e • R) F G = (d * e)^2 * fluctuation L R F G := by
  simp only [fluctuation, bracket, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  ring

end

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {F G : Matrix (J → C) (J → C) ℝ}

/-- All elementary probe pairs have the oriented sign. -/
def Associated (L R : Matrix (J → C) (J → C) ℝ) :=
  ∀ X Y : Probe J, 0 ≤ fluctuation L R (X.matrix C) (Y.matrix C)

namespace Associated

variable {L R : Matrix (J → C) (J → C) ℝ}

theorem scale (h : Associated L R) (d e : ℝ) : Associated (d • L) (e • R) := by
  intro X Y
  rw [fluctuation_scale]
  exact mul_nonneg (sq_nonneg _) (h X Y)

theorem limit {α : Type*} {l : Filter α} [NeBot l]
    {A B : α → Matrix (J → C) (J → C) ℝ}
    (hA : Tendsto A l (𝓝 L)) (hB : Tendsto B l (𝓝 R))
    (h : ∀ᶠ x in l, Associated (A x) (B x)) : Associated L R := by
  intro X Y
  exact ge_of_tendsto (fluctuation_limit hA hB _ _) (h.mono fun _ hx => hx X Y)

theorem positive (h : Associated L R) (hF : Oriented F) (hG : Oriented G) :
    0 ≤ covariance L R F G := Oriented.covariance_nonneg h hF hG

theorem comparison (h : Associated L R) (hF : Oriented F) (hG : Oriented G)
    {A B : Matrix (J → C) (J → C) ℝ} (hFA : Oriented (A - F)) (hGB : Oriented (B - G)) :
    covariance L R F G ≤ covariance L R A B := by
  have hA : Oriented A := by simpa using hFA.add hF
  have h₁ := h.positive hFA hG
  have h₂ := h.positive hA hGB
  rw [covariance_sub_left] at h₁
  rw [covariance_sub_right] at h₂
  exact (sub_nonneg.mp h₁).trans (sub_nonneg.mp h₂)

theorem signs (h : Associated L R) (a b : J × J) (i j : J) :
    0 ≤ covariance L R (spatial C a) (spatial C b) ∧
    0 ≤ covariance L R (transverse C i) (transverse C j) ∧
    covariance L R (spatial C a) (transverse C j) ≤ 0 ∧
    covariance L R (transverse C i) (spatial C b) ≤ 0 := by
  refine ⟨h.positive (.exchange a) (.exchange b), ?_, ?_, ?_⟩
  · simpa only [covariance_neg_left, covariance_neg_right, neg_neg]
      using h.positive (.opposite i) (.opposite j)
  · simpa only [covariance_neg_right, neg_nonneg] using h.positive (.exchange a) (.opposite j)
  · simpa only [covariance_neg_left, neg_nonneg] using h.positive (.opposite i) (.exchange b)

end Associated

variable [Nonempty C]

namespace Mesh

variable {n : ℕ} (M : Mesh 2 n J)

def cut (n : ℕ) (i : Fin 2) (j : J) := seam 2 n J (i,j)

theorem represents :
    Represents (M.transfer C 0) (M.transfer C 1) (M.model C) ⊥ univ
      (cut n 0) (cut n 1) M.scale := by
  intro A B
  have h := M.amplitude_eq (by decide : 0 < 2) ![A,B]
  rw [amplitude, ringProduct_two, ← Matrix.mul_assoc] at h
  have he : insertion n ![A,B] =
      (fun c => cutValue (cut n 0) A c * cutValue (cut n 1) B c) := by
    funext c
    simp [insertion, cutValue, tensor, Fin.prod_univ_two, cut]
  rw [he] at h
  exact h

theorem associated : Associated (M.transfer C 0) (M.transfer C 1) :=
  (M.represents (C := C)).nonneg rfl

end Mesh

theorem thermal_signs (s : Equiv.Perm J) (E : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Associated (Potts.heat (C := C) s E u) (Potts.heat s E v) := by
  have ht : ∀ i, 0 < (![u,v] : Fin 2 → ℝ) i := by
    intro i
    fin_cases i <;> assumption
  have hm := Mesh.transfer_limit (C := C) s ht (fun _ => .horizontal)
  have h := Associated.limit (hm 0) (hm 1) (Eventually.of_forall fun _ => Mesh.associated _)
  rw [heat_eq, heat_eq]
  exact h.scale _ _

end Quench.FK
