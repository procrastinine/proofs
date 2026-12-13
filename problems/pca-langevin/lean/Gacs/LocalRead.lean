import Gacs.MatchedRead

/-!
# A coupling that leaves the other variables alone

Each alternative may have its own split of the same set of strings into
an interaction region and its complement. On the complement a common
amplitude factors out. Distinct interaction regions may overlap.
-/

noncomputable section
open Finset

namespace Gacs.Feedback.Coupling

variable {X U V D Y : Type*} [Fintype X] [Fintype U] [Fintype V]

def Tracks (c : Coupling X) (r : X → D) (a b : X → ℝ) : Prop :=
  ∀ w : D → ℝ,
    c.fwd (fun x => w (r x) * a x) = (fun x => w (r x) * b x) ∧
    c.rev (fun x => w (r x) * b x) = (fun x => w (r x) * a x)

variable (e : X ≃ U × V)

def column (v : X → ℝ) (z : V) (u : U) := v (e.symm (u,z))

def extend (f : (U → ℝ) →ₗ[ℝ] (U → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := f (column e v (e x).2) (e x).1
  map_add' v w := by
    ext x
    change f (column e v (e x).2 + column e w (e x).2) (e x).1 = _
    rw [map_add]
    rfl
  map_smul' t v := by
    ext x
    change f (t • column e v (e x).2) (e x).1 = _
    rw [map_smul]
    rfl

omit [Fintype X] [Fintype U] [Fintype V] in
@[simp]
theorem col_extend (f : (U → ℝ) →ₗ[ℝ] (U → ℝ)) (v : X → ℝ) (z : V) :
    column e (extend e f v) z = f (column e v z) := by
  funext u
  change f (column e v (e (e.symm (u,z))).2) (e (e.symm (u,z))).1 = _
  rw [Equiv.apply_symm_apply]

theorem sum_cols (f : X → ℝ) :
    ∑ x, f x = ∑ z : V, ∑ u : U, f (e.symm (u,z)) := by
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type, sum_comm]

theorem mass_cols (v : X → ℝ) : mass v = ∑ z, mass (column e v z) :=
  sum_cols e (fun x => v x ^ 2)

theorem pair_cols (u v : X → ℝ) :
    pair u v = ∑ z, pair (column e u z) (column e v z) :=
  sum_cols e (fun x => u x * v x)

def localized (c : Coupling U) : Coupling X where
  fwd := extend e c.fwd
  rev := extend e c.rev
  dual u v := by
    rw [pair_cols e, pair_cols e (extend _ _ _)]
    exact sum_congr rfl fun z _ => by simp only [col_extend, c.dual]
  left v := by
    rw [mass_cols e, mass_cols e v]
    exact sum_le_sum fun z _ => by rw [col_extend]; exact c.left _
  right v := by
    rw [mass_cols e, mass_cols e v]
    exact sum_le_sum fun z _ => by rw [col_extend]; exact c.right _

def onProduct (a : U → ℝ) (p : V → ℝ) (x : X) : ℝ := a (e x).1 * p (e x).2

omit [Fintype X] [Fintype U] [Fintype V] in
theorem follows_product {r : U → Y} {label : X → D} {a b : U → ℝ}
    {f : (U → ℝ) →ₗ[ℝ] (U → ℝ)}
    (h : ∀ w : Y → ℝ, f (fun x => w (r x) * a x) = fun x => w (r x) * b x)
    (p : V → ℝ) (g : V → Y → D)
    (hg : ∀ x, label x = g (e x).2 (r (e x).1)) (w : D → ℝ) :
    extend e f (fun x => w (label x) * onProduct e a p x) =
      (fun x => w (label x) * onProduct e b p x) := by
  funext x
  let z := (e x).2
  let W : Y → ℝ := fun y => w (g z y) * p z
  have he : column e (fun x => w (label x) * onProduct e a p x) z =
      (fun u => W (r u) * a u) := by
    funext u
    simp only [column, onProduct, hg, Equiv.apply_symm_apply, W]
    ring
  change f (column e _ z) (e x).1 = _
  rw [he, h, hg]
  unfold W z onProduct
  ring

/-- The readout can combine the local record with arbitrary exterior data. -/
theorem tracks_localized {r : U → Y} {label : X → D} {a b : U → ℝ} {c : Coupling U}
    (h : c.Tracks r a b) (p : V → ℝ) (g : V → Y → D)
    (hg : ∀ x, label x = g (e x).2 (r (e x).1)) :
    (localized e c).Tracks label (onProduct e a p) (onProduct e b p) := by
  intro w
  exact ⟨follows_product e (fun W => (h W).1) p g hg w,
         follows_product e (fun W => (h W).2) p g hg w⟩

theorem local_read [Fintype Y] [DecidableEq Y] (r : U → Y) (label : X → D)
    (a b : U → ℝ) (p : V → ℝ) (g : V → Y → D)
    (hg : ∀ x, label x = g (e x).2 (r (e x).1)) (h : prob r a = prob r b) :
    (localized e (matchRead r a b h)).Tracks label
      (onProduct e a p) (onProduct e b p) :=
  tracks_localized e (fun W => ⟨follows r h W, follows r h.symm W⟩) p g hg

end Gacs.Feedback.Coupling
