module

public import Quench.FK.Thermal

/-!
# Spin and bond correlations of the finite quantum ring

For a single pair of centred one-site tests one connection probability
determines the answer. For a covariance of two Potts bonds there is an
additional contribution from two distinct components. In particular
all such bond covariances are nonnegative, including at unequal times.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Mesh

open Potts Matrix Filter Topology

variable {k n : ℕ} {J C : Type*}

def reading (u : Fin k) (f : (J → C) → ℝ) (i : Fin k) (b : J → C) : ℝ :=
  if i = u then f b else 1

def both (u v : Fin k) (f g : (J → C) → ℝ) (i : Fin k) (b : J → C) : ℝ :=
  reading u f i b * reading v g i b

def observation (n : ℕ) (u : Fin k) (f : (J → C) → ℝ) (c : Vertex k n J → C) :=
  f (fun j => c (mark n (u,j)))

theorem reading_eq (u : Fin k) (f : (J → C) → ℝ) :
    diagonalProduct n (reading u f) = observation n u f := by
  funext c
  simp [diagonalProduct, reading, observation]

theorem both_eq (u v : Fin k) (f g : (J → C) → ℝ) :
    diagonalProduct n (both u v f g) =
      fun c => observation n u f c * observation n v g c := by
  rw [← reading_eq, ← reading_eq]
  funext c
  simp only [diagonalProduct, both, prod_mul_distrib]

def bondMark (n : ℕ) (u : Fin k) (p : J × J) : Vertex k n J × Vertex k n J :=
  (mark n (u,p.1), mark n (u,p.2))

variable [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C]

def moment (s : Equiv.Perm J) (t : Fin k → ℝ) (f : Fin k → (J → C) → ℝ) :=
  thermal s t (fun i => diagonal (f i))

def connected (s : Equiv.Perm J) (t : Fin k → ℝ) (u v : Fin k) (f g : (J → C) → ℝ) :=
  moment s t (both u v f g) - moment s t (reading u f) * moment s t (reading v g)

variable (s : Equiv.Perm J) {t : Fin k → ℝ} (ht : ∀ i, 0 < t i) (a : Fin k → Axis)

theorem covariance_limit (hk : 0 < k) (u v : Fin k) (f g : (J → C) → ℝ) :
    Tendsto (fun n => ((refineTime s ht a n).model C).spinCov (periodic k n J) univ
      (observation n u f) (observation n v g)) atTop (𝓝 (connected s t u v f g)) := by
  have h := (Mesh.diagonal_limit s ht a hk (both u v f g)).sub
    ((Mesh.diagonal_limit s ht a hk (reading u f)).mul
      (Mesh.diagonal_limit s ht a hk (reading v g)))
  simp only [both_eq, reading_eq] at h
  exact h

theorem pair_limit (hk : 0 < k) (u v : Fin k) (x y : J) (f g : C → ℝ)
    (hf : ∑ c, f c = 0) :
    Tendsto (fun n => ((∑ c, f c * g c) / q C) *
      ((refineTime s ht a n).model C).prob (periodic k n J) univ
        (mark n (u,x),mark n (v,y))) atTop
      (𝓝 (moment s t (both u v (fun b => f (b x)) (fun b => g (b y))))) := by
  have h := Mesh.diagonal_limit s ht a hk (both u v (fun b => f (b x)) (fun b => g (b y)))
  simp only [both_eq, observation] at h
  exact h.congr fun n => Model.spin_pair _ _ _ rfl _ _ f g hf

theorem bond_limit (hk : 0 < k) (hq : 1 < q C) (u : Fin k) (p : J × J) :
    Tendsto (fun n => ((refineTime s ht a n).model C).prob (periodic k n J) univ
      (bondMark n u p)) atTop (𝓝 (moment s t (reading u (bond (C := C) p)))) := by
  have h := Mesh.diagonal_limit s ht a hk (reading u (bond (C := C) p))
  simp only [reading_eq] at h
  exact h.congr fun n => Model.bond_mean _ _ _ (C := C) rfl hq (bondMark n u p)

theorem bond_covariance_limit (hk : 0 < k) (hq : 1 < q C) (u v : Fin k) (p r : J × J) :
    Tendsto (fun n =>
      let P := (refineTime s ht a n).model C
      let w := periodic k n J
      let b := bondMark n u p
      let d := bondMark n v r
      P.cov w univ (P.connect w b) (P.connect w d) +
        P.mean w univ (fun ω => joinGain (w ⊔ links P.ends ω) b d) / (q C - 1))
      atTop (𝓝 (connected s t u v (bond (C := C) p) (bond r))) := by
  exact (covariance_limit s ht a hk u v (bond (C := C) p) (bond r)).congr fun n =>
    Model.bond_decomposition _ _ _ (C := C) rfl hq (bondMark n u p) (bondMark n v r)

include ht in
theorem quantum_bond_nonneg (hk : 0 < k) (hq : 1 < q C) (u v : Fin k) (p r : J × J) :
    0 ≤ connected s t u v (bond (C := C) p) (bond r) := by
  refine ge_of_tendsto' (covariance_limit s ht (fun _ => .horizontal) hk u v
    (bond (C := C) p) (bond r)) fun n => ?_
  exact Model.bond_nonneg _ _ _ (C := C) rfl hq (bondMark n u p) (bondMark n v r)

end Quench.FK.Mesh
