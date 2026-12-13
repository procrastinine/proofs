module

public import Quench.Potts.Columns.BlockReading

/-!
# A length estimate for the actual nonlinear release
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Spatial.Slab

open Matrix Heat
open scoped Classical

universe u
variable {C Y : Type u} [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]
  {β d : ℝ} {n l p : ℕ} {a : C → ℝ}

local notation "Ω" n:arg => (Fin n → C)
local notation "Op" n:arg => (Matrix (Fin n → C) (Fin n → C) ℂ)

open Kubo Kubo.Locality NormedSpace
open scoped Matrix.Norms.L2Operator

variable [Nonempty C] {k m : ℕ} {f g : C → ℝ} {r b t h F R M : ℝ}

def leakage (q F b t : ℝ) (m : ℕ) :=
  |b| * (F * (1/2:ℝ)^radius m * Real.exp (16*q*|t|))

def expense (R M r : ℝ) (k : ℕ) :=
  4 * r^(2*k) * Real.sqrt (2 * (Real.exp R * M)) / (R/2)

def reading (β h b t : ℝ) (f g : C → ℝ) (n : ℕ) :=
  b * spatial β t f n (fun _ => g) h

theorem reading_error (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F)
    (β h b t : ℝ) (g : C → ℝ) (m l : ℕ) [NeZero m] [NeZero l] :
    |reading β h b t f g (m+l) -
      (expected β (field β h g) (detector b t f (centre m)) l).re| ≤
      leakage (q C) F b t m := by
  rw [reading,← physical β h b t f g ((centre m).castAdd l),← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  exact expectation_error (X_hermitian _ _ _) (detector_hermitian _ _ _ _)
    (join_hermitian (detector_hermitian _ _ _ _) isHermitian_one) (locality hF hf m l b t)

def RealTest (β : ℝ) (a : C → ℝ) (n : ℕ) (r : ℝ) :=
  Z β a n ^ 2 < (1+r) * Z β a (2*n)

def Moment (β : ℝ) (a : C → ℝ) (b t : ℝ) (f : C → ℝ) (m : ℕ) [NeZero m] (M R : ℝ) :=
  BoundedTilt (M * Z β a (m+m)) (X β a (m+m))
    (detector b t f ((centre m).castAdd m)) R

theorem lengths_aux {l' : ℕ} [NeZero m]
    (hβ : 0 < β) (hn : 0 < n) (hk : 0 < k) (hm : m = k*n)
    (hl : 2*m ≤ l) (hl' : 2*m ≤ l') (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : RealTest β (field β h g) n r) (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F)
    (hR : 0 < R) (hM : 0 < M) (hd : Moment β (field β h g) b t f m M R)
    (hb : leakage (q C) F b t m ≤ 1) :
    |reading β h b t f g (m+l) - reading β h b t f g (m+l')| ≤
      2 * leakage (q C) F b t m + expense R M r k := by
  have hmp := NeZero.pos m
  let : NeZero l := ⟨by omega⟩
  let : NeZero l' := ⟨by omega⟩
  let D := detector b t f (centre m)
  have hh : BoundedTilt (Real.exp R * M * Z β (field β h g) (m+m))
      (X β (field β h g) (m+m)) (front m D) R := by
    rw [mul_assoc]
    have hle : ‖front m D - detector b t f ((centre m).castAdd m)‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact (locality hF hf m m b t).trans hb
    have ht := tilt_error hd (join_hermitian (detector_hermitian _ _ _ _) isHermitian_one) hle
    rwa [mul_one] at ht
  have hx := tilt_comparison hβ hn hk hm hl hl' hr hr' he hR
    (mul_pos (Real.exp_pos _) hM) (detector_hermitian b t f (centre m)) hh
  let e := fun l => (expected β (field β h g) D l).re
  have h₀ : |e l - e l'| ≤ expense R M r k := (Complex.abs_re_le_norm _).trans hx
  have h₁ : |reading β h b t f g (m+l) - e l| ≤ leakage (q C) F b t m :=
    reading_error hF hf β h b t g m l
  have h₂ : |reading β h b t f g (m+l') - e l'| ≤ leakage (q C) F b t m :=
    reading_error hF hf β h b t g m l'
  rw [abs_le] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

theorem lengths {L L' : ℕ} [NeZero m]
    (hβ : 0 < β) (hn : 0 < n) (hk : 0 < k) (hm : m = k*n)
    (hl : 3*m ≤ L) (hl' : 3*m ≤ L') (hr : 0 ≤ r) (hr' : r ≤ 1)
    (he : RealTest β (field β h g) n r) (hF : 0 ≤ F) (hf : ∀ c, |f c| ≤ F)
    (hR : 0 < R) (hM : 0 < M) (hd : Moment β (field β h g) b t f m M R)
    (hb : leakage (q C) F b t m ≤ 1) :
    |reading β h b t f g L - reading β h b t f g L'| ≤
      2 * leakage (q C) F b t m + expense R M r k := by
  rw [show L = m + (L-m) by omega, show L' = m + (L'-m) by omega]
  exact lengths_aux hβ hn hk hm (by omega) (by omega) hr hr' he hF hf hR hM hd hb

end Quench.Potts.Spatial.Slab
end
