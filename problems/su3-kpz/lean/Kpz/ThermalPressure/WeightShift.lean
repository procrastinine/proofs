import Kpz.Yangian.Cominuscule
import Kpz.ThermalPressure.Chart

/-!
# Pole locations from positive integral root heights

The phase bound needs only a positive integral pairing with the Weyl vector.
For a family of different auxiliary powers it is enough that the number of
axes and their heights are bounded, independently of the power.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.ThermalState.Fusion
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalPressure

namespace Kpz.Yangian.Cominuscule

variable {N : ℕ} {G : LieAlg N} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {A : Rep G ι} {B : Rep G κ} {I J L : Type*}
    [Fintype I] [Fintype J] [Fintype L] {S : PairSpectrum A B J} {s p : ℕ}
    {C : Cominuscule S s p I L}


def IntegralHeights (C : Cominuscule S s p I L) : Prop :=
  ∀ i, ∃ h : ℕ, 1 ≤ h ∧ C.ρ ⬝ᵥ C.roots.γ i = h

lemma IntegralHeights.phases (h : C.IntegralHeights) : Phases C.chart := by
  intro j i n hn
  obtain ⟨u,hu,he⟩ := h i
  change n < C.m j i at hn
  have hm := C.bounded j i
  refine ⟨(s : ℤ) + p + u - 2*n - 1,by omega,?_⟩
  change C.axis i (n+1) - C.axis i n = _
  rw [C.axis_diff,he]
  push_cast
  rfl

theorem depth {k D : ℕ} {i : RowIndex k}
    (C : Cominuscule S (i.2+1) p I L)
    (hl : Fintype.card I * p ≤ D)
    (hu : ∀ a, (p:ℝ) + C.ρ ⬝ᵥ C.roots.γ a ≤ D) : Depth C.chart i D where
  length j := by
    refine le_trans (Finset.sum_le_sum fun a _ => (C.bounded j a).trans (min_le_right _ _)) ?_
    simpa using hl
  shift j a n hn := by
    change n < C.m j a at hn
    have hm : (n:ℝ) + 1 ≤ p := by exact_mod_cast (show n+1 ≤ p by have := C.bounded j a;omega)
    change |C.axis a (n+1) - C.axis a n + ((i.2:ℝ)+1)| ≤ D
    rw [C.axis_diff]
    push_cast
    exact abs_le.mpr ⟨by linarith [hu a],by linarith [hu a,C.dominant a]⟩

lemma square_swap {d : ℕ} {V : Rep G (Fin d)} {T : TensorSquare V J}
    {C : Cominuscule T.pair s s I L} {j : J}
    (he : T.ε j = 1) (h : ∀ i, C.m j i = 0) :
    spectralGate T.pair C.chart 0 = swapM := by
  have hr := raw_labels C.chart j h 0
  rw [Complex.ofReal_zero] at hr
  rw [spectralGate,hr]
  exact TensorSquare.regular_at_zero (C.phases j) he

end Kpz.Yangian.Cominuscule
