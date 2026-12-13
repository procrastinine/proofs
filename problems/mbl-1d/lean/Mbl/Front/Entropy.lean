module

public import Mbl.Front.Rate
public import Mbl.Localization.Entanglement.Front
public import Mbl.Localization.Entanglement.InfiniteCut

/-!
# Entropy at every sufficiently large observation time

A spectral description on a sequence of interior intervals suffices. The
dimensions of the exterior spaces, the embeddings and the conditional phases
are allowed to depend on the full volume. The limiting entropy requires only
Cauchy convergence of states up to isometries on the two sides.
-/

@[expose] public section
noncomputable section

namespace Mbl.Front

open Filter Real
open scoped Topology

open Matrix Finset Mbl.Memory Mbl.LateTime Mbl.Localization.Entanglement
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

def separation (r p C : ℝ) := exp (-exp (C * r ^ (1 / p)))

def decay (r c : ℝ) := exp (-(c*r))

def fourthBound (T r p c C : ℝ) :=
  8 * ((1 + 17 / (T * separation r p C)) * decay r c + (decay r c)^4)

section

variable {A D : Type*} [Fintype A] [Fintype D] [DecidableEq D]
    {T r p a c C : ℝ} {Y : ℝ → Matrix A D ℂ}

/-- An interior spectral expansion at radius r. Pair sums need to be separated
only within each individual exterior configuration. -/
inductive Resolved (Y : ℝ → Matrix A D ℂ) (r p c C : ℝ) : Prop where
  | of_expansion {B F I L R : Type}
      [Fintype B] [Fintype F] [Fintype I] [Fintype L] [Fintype R]
      [DecidableEq B] [DecidableEq F] [DecidableEq L] [DecidableEq R] [Nonempty R]
      {V : Matrix A (B × L) ℂ} {W : Matrix D (F × R) ℂ} {w : B → F → ℂ}
      {X : B → F → I → Matrix L R ℂ} {E : B → F → I → ℝ}
      (hw : ∑ b, ∑ f, ‖w b f‖^2 ≤ 1)
      (hgap : ∀ b f, PairGap (E b f) (separation r p C))
      (hpur : ∀ b f, frobSq (rightDensity (X b f)) + frobSq (leftDensity (X b f)) ≤ decay r c)
      (hv : Vᴴ * V = 1) (hw' : Wᴴ * W = 1)
      (herr : ∀ t, frobSq (Y t - embed V W
        (Exterior.weighted w (fun b f => Moment.wave (X b f) (E b f) t))) ≤
          (decay r c)^2) : Resolved Y r p c C

/-- Fourth moment bound with no dependence on exterior dimensions. -/
theorem Resolved.fourth [Nonempty D] (h : Resolved Y r p c C)
    (hy : Continuous Y) (hT : 0 < T) :
    mean (fun t => ‖Y t‖^4) T ≤ fourthBound T r p c C := by
  cases h with
  | of_expansion hw hgap hpur hv hw' herr =>
    exact Exterior.assembled_fourth hw hgap (exp_pos _) hpur (exp_pos _).le
      hv hw' hy hT (exp_pos _).le (fun t _ => herr t)

lemma Window.fourthBound_le (h : Window r (log (log T)) p a c C) (hT : 1 < T)
    (hc : 0 < c) (hC : 0 ≤ C) :
    exp (2 * (log (log T))^a) * fourthBound T r p c C ≤ exp (-((log (log T))^a)) := by
  have hr : 0 < r := zero_lt_one.trans_le h.one_le
  exact low_entropy_error h.entropy (mul_nonneg hc.le hr.le)
    (h.time hT hc hC (le_refl (separation r p C))) (exp_pos _).le
    le_rfl (exp_pos _).le le_rfl

theorem Resolved.fraction [Nonempty D] (h : Resolved Y r p c C)
    (hy : Continuous Y) (hu : ∀ t, frobSq (Y t) = 1)
    (hh : Window r (log (log T)) p a c C) (hT : 1 < T) (hc : 0 < c) (hC : 0 ≤ C) :
    timeFraction {t | minEntropy (Y t) < (log (log T)) ^ a} T ≤
      exp (-((log (log T)) ^ a)) := by
  have ht := zero_lt_one.trans hT
  exact (fraction_minEntropy hy hu ht _).trans
    ((mul_le_mul_of_nonneg_left (h.fourth hy ht) (exp_pos _).le).trans
      (hh.fourthBound_le hT hc hC))

end

end Mbl.Front
