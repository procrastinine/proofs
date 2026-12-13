module

public import Kpz.Profile.WaveUniformCut

/-!
# Changing the observation length by averaging diagonal translates

For two commuting evolutions, the difference of their cuts over a
single time interval has orthogonal translates in the diagonal
direction. Its accumulated norm therefore grows as the square root
of the number of translates. The additive identities allow the same
estimate for longer intervals, with one factor for their length.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

open Finset
open scoped InnerProductSpace

namespace Segment

variable {V : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Forward translations on a fixed time grid. The variance budget
`V` is the product of the variance rate and the grid spacing. -/
structure Translation (P : Submodule ℂ E) (V : ℝ) where
  U : ℕ → E ≃ₗᵢ[ℂ] E
  f : ℕ → E
  orbit : ∀ j k x, U (j+k) x = U j (U k x)
  additive : ∀ j k, f (j+k) = f j + U j (f k)
  forward : ∀ j x, x ∈ P → U j x ∈ P
  past : ∀ j, f j ∈ P
  fresh : ∀ j x, x ∈ P → ⟪f j, U j x⟫_ℂ = 0
  variance : ∀ j, ‖f j‖^2 ≤ V*j

/-- Two directions use the same past and the same additive cut. -/
structure Directions (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (V : ℝ) where
  past : Submodule ℂ E
  A : Translation past V
  B : Translation past V
  commute : ∀ j k x, A.U j (B.U k x) = B.U k (A.U j x)
  exchange : ∀ j k, A.f j + A.U j (B.f k) = B.f k + B.U k (A.f j)

namespace Translation

variable {P : Submodule ℂ E} (A : Translation P V)

lemma self (j k : ℕ) (x : E) : A.U j (A.U k x) = A.U k (A.U j x) := by
  rw [← A.orbit,← A.orbit,Nat.add_comm]

lemma cut_self (j k : ℕ) : A.f j + A.U j (A.f k) = A.f k + A.U k (A.f j) := by
  rw [← A.additive,← A.additive,Nat.add_comm]

lemma cut_zero : A.f 0 = 0 := by
  have h := A.variance 0
  rw [Nat.cast_zero,mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith only [h,norm_nonneg (A.f 0)])

end Translation

namespace Directions

variable (D : Directions E V)

def F (n : ℕ) := D.A.f n - D.B.f n

def U (n : ℕ) (x : E) := D.A.U n (D.B.U n x)

def Q (n : ℕ) := D.A.f n + D.A.U n (D.B.f n)

def accumulate (n m : ℕ) := ∑ k ∈ range m, D.U k (D.F n)

lemma F_succ (n : ℕ) : D.F (n+1) = D.A.U 1 (D.F n) + D.B.U n (D.F 1) := by
  unfold F
  rw [D.A.additive,D.A.cut_self n 1,D.B.additive,map_sub,map_sub]
  have h := D.exchange 1 n
  linear_combination (norm := abel) h

lemma U_add (j k : ℕ) (x : E) : D.U (j+k) x = D.U j (D.U k x) := by
  rw [U,U,U,D.A.orbit,D.B.orbit,D.commute k j]

lemma U_F (k n : ℕ) :
    D.F n - D.U k (D.F n) = D.B.U n (D.Q k) - D.A.U n (D.Q k) := by
  unfold F U Q
  rw [map_sub,map_sub,map_add,map_add,← D.commute k n,D.A.self n k]
  have ha := D.A.cut_self n k
  have hb := congrArg (D.A.U k) (D.B.cut_self n k)
  have hc := congrArg (D.A.U k) (D.exchange n k)
  have hd := D.exchange k n
  simp only [map_add] at hb hc
  linear_combination (norm := abel) ha - hb + hc + hd

lemma Q_square (k : ℕ) : ‖D.Q k‖^2 ≤ 2*(V*k) := by
  have he := D.A.fresh k _ (D.B.past k)
  rw [Q,norm_add_sq (𝕜 := ℂ),he,map_zero,mul_zero,add_zero,LinearIsometryEquiv.norm_map]
  linarith only [D.A.variance k,D.B.variance k]

lemma orthogonal {j k : ℕ} (hjk : j < k) :
    ⟪D.U j (D.F 1),D.U k (D.F 1)⟫_ℂ = 0 := by
  have hh : D.F 1 ∈ D.past := D.past.sub_mem (D.A.past _) (D.B.past _)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hjk.le
  obtain ⟨v,hv⟩ : ∃ v : ℕ, u = 1+v := ⟨u-1,by omega⟩
  rw [hu,D.U_add]
  unfold U
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,hv]
  have hw := D.A.forward v _ (D.B.forward v _ hh)
  change ⟪D.F 1,D.U (1+v) (D.F 1)⟫_ℂ = 0
  rw [D.U_add]
  let a := D.U v (D.F 1)
  change a ∈ D.past at hw
  change ⟪D.A.f 1 - D.B.f 1,D.A.U 1 (D.B.U 1 a)⟫_ℂ = 0
  rw [inner_sub_left,D.A.fresh _ _ (D.B.forward _ _ hw),D.commute,
    D.B.fresh _ _ (D.A.forward _ _ hw),sub_zero]

lemma accumulate_one (m : ℕ) : ‖D.accumulate 1 m‖^2 = m*‖D.F 1‖^2 := by
  induction m with
  | zero => simp [accumulate]
  | succ m ih =>
    have ho : ⟪D.accumulate 1 m,D.U m (D.F 1)⟫_ℂ = 0 := by
      rw [accumulate,sum_inner]
      exact Finset.sum_eq_zero (fun _ h => D.orthogonal (mem_range.mp h))
    rw [accumulate,Finset.sum_range_succ,← accumulate,norm_add_sq (𝕜 := ℂ),ho,ih,
      map_zero,mul_zero,add_zero,U,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma accumulate_succ (n m : ℕ) :
    D.accumulate (n+1) m = D.A.U 1 (D.accumulate n m) + D.B.U n (D.accumulate 1 m) := by
  unfold accumulate
  rw [map_sum,map_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [D.F_succ,U,U,U,map_add,map_add,← D.commute 1 k,D.A.self k 1,
    D.B.self k n,D.commute k n]

lemma accumulate_bound (n m : ℕ) :
    ‖D.accumulate n m‖ ≤ n*‖D.accumulate 1 m‖ := by
  induction n with
  | zero => simp [accumulate,F,Translation.cut_zero,U]
  | succ n ih =>
    rw [D.accumulate_succ]
    refine (norm_add_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add ih le_rfl

end Directions

end Segment

end Kpz.Profile.UniformColour.Certificate
