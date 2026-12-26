import Kpz.Graded.EnergySites

/-!
# The derivative of the energy current is a difference of translates

The two outside commutators are translates with opposite signs by Jacobi.
Together with the identity for the central bonds this gives the local
conservation law in the infinite-volume dynamics.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.Setting Kpz.Rows

namespace Kpz.Graded

variable {d : ℕ} [NeZero d] (odd : Fin d → Prop) [DecidablePred odd]

/-- A graded swap with left endpoint i in a frame of length L. -/
def placed (L i : ℕ) := padL d 0 L i 2 (bond odd).h

/-- Multiplication by i gives the Hermitian energy current. -/
def energyDensity :=
  placed odd 3 0 * placed odd 3 1 - placed odd 3 1 * placed odd 3 0

private def energyFlux :=
  let A := placed odd 4 0
  let B := placed odd 4 1
  let C := placed odd 4 2
  B + B - (A * (B*C-C*B) - (B*C-C*B) * A)

lemma pad_placed {L n i j : ℕ} (h : i + n ≤ L) (hj : j + 2 ≤ n) :
    padL d 0 L i n (placed odd n j) = placed odd L (i+j) := by
  unfold placed
  rw [← Bond.padL_shift 0 (i : ℤ) n j 2 (bond odd).h, padL_padL h hj]

private lemma frame_five : (bond odd).HZ 0 5 =
    placed odd 5 0 + placed odd 5 1 + placed odd 5 2 + placed odd 5 3 := by
  rw [Bond.HZ, show Finset.Ico (0 : ℤ) (0 + ((5 : ℕ) : ℤ)) = {0,1,2,3,4} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1,2,3,4} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2,3,4} : Finset ℤ)),
    Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3,4} : Finset ℤ)),
    Finset.sum_insert (by decide : (3 : ℤ) ∉ ({4} : Finset ℤ)), Finset.sum_singleton]
  norm_num [Bond.bondF, placed, add_assoc]

private lemma gradient_algebra {R : Type*} [Ring R] (A B C D : R)
    (h : (B+C) * (B*C-C*B) - (B*C-C*B) * (B+C) = (C-B)+(C-B)) (hBD : B*D = D*B) :
    (A+B+C+D) * (B*C-C*B) - (B*C-C*B) * (A+B+C+D) =
      C + C - (B * (C*D-D*C) - (C*D-D*C)*B) -
        (B + B - (A * (B*C-C*B) - (B*C-C*B)*A)) := by
  calc
    _ = (B+C) * (B*C-C*B) - (B*C-C*B) * (B+C) +
        (A*(B*C-C*B) - (B*C-C*B)*A) - (B*(C*D-D*C)-(C*D-D*C)*B) +
        (D*B-B*D)*C - C*(D*B-B*D) := by noncomm_ring
    _ = _ := by rw [h, hBD]; noncomm_ring

set_option maxHeartbeats 600000 in
theorem energy_gradient :
    ∃ x ∈ Loc d, (bond odd).Kfun (emb 1 3 (energyDensity odd)) = Sh 1 x - x := by
  refine ⟨emb 0 4 (energyFlux odd), emb_mem_Loc .., ?_⟩
  have hc := congrArg (padL d 0 5 1 3) (energy_sites odd)
  simp only [two_mul, map_add, map_sub, padL_mul (by decide : 1 + 3 ≤ 5)] at hc
  have hs (j : ℕ) (hj : j + 2 ≤ 3) :
      padL d 0 5 1 3 (padL d 0 3 j 2 (bond odd).h) = placed odd 5 (1+j) :=
    pad_placed odd (by decide) hj
  rw [hs 0 (by decide), hs 1 (by decide)] at hc
  have hBD : placed odd 5 1 * placed odd 5 3 = placed odd 5 3 * placed odd 5 1 :=
    padL_comm_of (by decide : 1 + 2 ≤ 5) 0 _
      (comm_padL (by decide : 3 + 2 ≤ 5) 0 _ _ (by decide) (by decide))
      (comm_padL (by decide : 3 + 2 ≤ 5) 0 _ _ (by decide) (by decide))
  have hw : emb 0 5 (padL d 0 5 1 3 (energyDensity odd)) = emb 1 3 (energyDensity odd) := by
    rw [emb_padL (by decide)]; rfl
  rw [← hw, (bond odd).K_emb_frame 0 5 _ (a := 1) (r := 3)
    (by rw [hw]; exact emb_mem 1 (energyDensity odd)) (by decide) (by decide), frame_five, Sh_emb]
  have hx (i : ℕ) (hi : i + 4 ≤ 5) :
      emb ((i : ℕ) : ℤ) 4 (energyFlux odd) = emb 0 5 (padL d 0 5 i 4 (energyFlux odd)) := by
    rw [emb_padL hi, zero_add]
  have h₁ := hx 1 (by decide)
  have h₀ := hx 0 (by decide)
  rw [Nat.cast_one] at h₁
  rw [Nat.cast_zero] at h₀
  rw [zero_add, h₁, h₀, ← emb_sub]
  apply congrArg (emb 0 5)
  simp (disch := decide) only [energyDensity, energyFlux, map_sub, map_add, padL_mul, pad_placed]
  exact gradient_algebra (placed odd 5 0) (placed odd 5 1) (placed odd 5 2) (placed odd 5 3) hc hBD

end Kpz.Graded
