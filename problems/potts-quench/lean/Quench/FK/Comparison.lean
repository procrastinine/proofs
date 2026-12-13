module

public import Quench.FK.Open

/-!
# A heat matrix element controlled by uncoloured wirings

Only two local estimates are needed in this reduction. A decreasing
event of probability at least ε must separate the interior from the
prescribed colours. Uniform control of the observable is needed for
the boundary identifications produced by the exterior and by forcing
additional equalities of the marked colours. The price of this
reduction is uniform in the size of the ring and in the time mesh.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Mesh

open Potts Matrix Filter Topology

variable {n : ℕ} {I J C : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C] [Nonempty C]
  (M : Mesh 2 n J) (ι : I → J) (Y : Matrix (I → C) (I → C) ℝ)

/-- A box chosen around the insertion with the two estimates at that box. -/
structure Comparison (x y : J → C) (ε L : ℝ) where
  A : Finset (Edge 2 n J)
  screen : (M.model C).Screen
    (rest (middle n) ι ⊔ forced (outside n) (pattern x y))
    (active (middle n) ι) A Aᶜ (representative (outside n) (pattern x y)) ε
  bound : ∀ ξ ⊆ Aᶜ, ∀ U ∈ (offDiag (Set.range (pattern x y))).powerset,
    |(M.model C).insertion (rest (middle n) ι ⊔ forced (outside n) (pattern x y) ⊔
      links M.ends ξ ⊔ links (Prod.map (representative (outside n) (pattern x y))
        (representative (outside n) (pattern x y))) U) (active (middle n) ι) A
      (cutValue (middle n ∘ ι) Y)| ≤ L

def price (C : Type*) [Fintype C] (ε : ℝ) :=
  2 ^ (Fintype.card C * Fintype.card C) * q C ^ Fintype.card C / ε

variable {M ι Y} {x y : J → C} {ε L : ℝ}

theorem price_nonneg (C : Type*) [Fintype C] (hε : 0 < ε) : 0 ≤ price C ε := by
  unfold price q
  positivity

theorem Comparison.entry (D : M.Comparison ι Y x y ε L)
    (hY : ∀ (u : Equiv.Perm C) (a b : I → C), Y (u ∘ a) (u ∘ b) = Y a b)
    (hε : 0 < ε) (hL : 0 ≤ L) :
    |(M.transfer C 0 * extend ι Y * M.transfer C 1) x y| ≤
      price C ε * L * (M.transfer C 0 * M.transfer C 1) x y := by
  have h := (M.model C).pattern_bound (rest (middle n) ι) (active (middle n) ι) D.A D.Aᶜ
    disjoint_compl_right rfl (outside n) (pattern x y) (compatible ι x y)
    (invariant_matrix (middle n ∘ ι) Y hY) hL hε D.screen D.bound
  have hc : D.A ∪ D.Aᶜ = univ := sup_compl_eq_top
  rw [hc] at h
  obtain ⟨hp,h⟩ := h
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
  rw [M.open_local, M.open_id ι, abs_mul, abs_of_pos M.scale_pos,
    mul_left_comm (price C ε * L)]
  exact mul_le_mul_of_nonneg_left h M.scale_pos.le

omit [Nonempty C] [DecidableEq C] in
theorem scaled_entry {A B : Matrix (J → C) (J → C) ℝ} {d K : ℝ}
    (h : |(A * extend ι Y * B) x y| ≤ K * (A * B) x y) :
    |(d • A * extend ι Y * d • B) x y| ≤ K * (d • A * d • B) x y := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc d d]
  rw [abs_mul, abs_of_nonneg (mul_self_nonneg d), mul_left_comm K]
  exact mul_le_mul_of_nonneg_left h (mul_self_nonneg d)

/-- The estimate passes to the two heat kernels, with any choice of
the energy origin. It suffices to have the local bounds eventually
on finer meshes for each prescribed pair of endpoint rows. -/
theorem heat_entry {s : Equiv.Perm J} (E : ℝ) {u : ℝ} (hu : 0 < u)
    (a : Fin 2 → Axis)
    (hY : ∀ (v : Equiv.Perm C) (b c : I → C), Y (v ∘ b) (v ∘ c) = Y b c)
    (hε : 0 < ε) (hL : 0 ≤ L)
    (h : ∀ᶠ n in atTop, Nonempty ((refineTime s (t := fun _ => u) (fun _ => hu) a n).Comparison
      ι Y x y ε L)) :
    |(Potts.heat (C := C) s E u * extend ι Y * Potts.heat (C := C) s E u) x y| ≤
      price C ε * L * Potts.heat (C := C) s E (u+u) x y := by
  let d := Real.exp (u * (E - 2 * Fintype.card J))
  let R := refineTime s (t := fun _ => u) (fun _ => hu) a
  let A := fun n i => d • (R n).transfer C i
  have ha (i : Fin 2) : Tendsto (fun n => A n i) atTop (𝓝 (Potts.heat (C := C) s E u)) := by
    rw [heat_eq]
    exact tendsto_const_nhds.smul (transfer_limit s (t := fun _ => u) (fun _ => hu) a i)
  have h₁ := ((ha 0).mul_const (extend ι Y)).mul (ha 1)
  have h₂ := (ha 0).mul (ha 1)
  rw [heat_add]
  apply le_of_tendsto_of_tendsto
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h₁ x) y).abs
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h₂ x) y).const_mul _)
  filter_upwards [h] with n hn
  exact scaled_entry (d := d) (hn.some.entry hY hε hL)

end Quench.FK.Mesh
