import Kpz.ThermalCells.CellRows

/-!
# Sweeps near an exchange of register and site

Suppose that at zero rapidity conjugation by the gate takes every operator on
the register to an operator on the site. Then an operator that no longer acts on
the sites still to be swept is moved off the register completely by the next
gate, and the later gates leave it alone. At a nearby rapidity the gate differs
from the exchange by `ε` in operator norm, and the part that remains on the
register after one more site is smaller by a factor of the order `ε`.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.ThermalTransport
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalPressure.Origin

variable {α : Type} [Fintype α] [DecidableEq α] {d r : ℕ}

/-- Conjugation by the gate takes every register operator to a site operator. -/
def Exchanges (g : Matrix (α × Fin d) (α × Fin d) ℂ) : Prop :=
  ∀ A : Matrix α α ℂ, ∃ B : Matrix (Fin d) (Fin d) ℂ,
    g * auxHom α (Fin d) A * gᴴ = siteHom α (Fin d) B

/-- An operator that acts as the identity on site `k`. -/
def Idle (k : Fin r) (Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ) : Prop :=
  ∀ Y : Matrix (Fin d) (Fin d) ℂ, Commute Z (siteHom α (Cfg d r) (loc k Y))

namespace Idle

variable {k : Fin r} {Z Z' : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}

lemma add (h : Idle k Z) (h' : Idle k Z') : Idle k (Z + Z') := fun Y => (h Y).add_left (h' Y)

lemma sub (h : Idle k Z) (h' : Idle k Z') : Idle k (Z - Z') := fun Y => (h Y).sub_left (h' Y)

lemma mul (h : Idle k Z) (h' : Idle k Z') : Idle k (Z * Z') := fun Y => (h Y).mul_left (h' Y)

lemma star (h : Idle k Z) : Idle k Zᴴ := by
  intro Y
  have e := congrArg Matrix.conjTranspose (h Yᴴ).eq
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_siteHom,conjTranspose_loc,
    conjTranspose_conjTranspose] at e
  exact e.symm

lemma aux (A : Matrix α α ℂ) : Idle k (auxHom α (Cfg d r) A) := fun _ => aux_site_comm _ _

lemma thA {j : Fin r} (hkj : k ≠ j) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    Idle k (thA j X) := fun _ =>
  (commute_siteHom_thA (fun _ _ => loc_comm hkj _ _) X).symm

end Idle

lemma Idle.conj {k j : Fin r} (hkj : k ≠ j) {Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (h : Idle k Z) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    Idle k ((Kpz.Rows.thA j X)ᴴ * Z * Kpz.Rows.thA j X) :=
  ((Idle.thA hkj X).star.mul h).mul (Idle.thA hkj X)

variable [Nonempty α]

/-- An operator commuting with all register operators acts on the sites only. -/
lemma eq_site {Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (h : ∀ A : Matrix α α ℂ, Commute Z (auxHom α (Cfg d r) A)) :
    Z = siteHom α (Cfg d r) (ptrA Z) := by
  let U := (stdMU α).map (auxHom α (Cfg d r))
  have hc : U.Comm Z := fun a b => (h _).eq
  rw [← stdMU_ptr Z]
  exact (U.ptr_of_comm hc).symm

/-- A site operator acting as the identity on site `k` commutes with every gate there. -/
lemma site_commute {k : Fin r} {Y : Matrix (Cfg d r) (Cfg d r) ℂ}
    (h : Idle k (siteHom α (Cfg d r) Y)) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    Commute (siteHom α (Cfg d r) Y) (Kpz.Rows.thA k X) := by
  refine commute_siteHom_thA (fun a b => ?_) X
  apply siteHom_injective (α := α)
  rw [map_mul,map_mul]
  exact (h (eu a b)).eq

omit [Nonempty α] in
/-- After the exchange at site `j`, an operator acting as the identity on that site no longer
acts on the register. -/
lemma moved_aux {g : Matrix (α × Fin d) (α × Fin d) ℂ} (hg : Exchanges g)
    (hu : gᴴ * g = 1) (hu' : g * gᴴ = 1) {j : Fin r}
    {Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ} (h : Idle j Z) (A : Matrix α α ℂ) :
    Commute ((Kpz.Rows.thA j g)ᴴ * Z * Kpz.Rows.thA j g) (auxHom α (Cfg d r) A) := by
  obtain ⟨B,hB⟩ := hg A
  set G := Kpz.Rows.thA j g with hG
  have h₁ : Gᴴ * G = 1 := by rw [hG,← thA_conjTranspose,← map_mul,hu,map_one]
  have h₂ : G * Gᴴ = 1 := by rw [hG,← thA_conjTranspose,← map_mul,hu',map_one]
  have hm : G * auxHom α (Cfg d r) A * Gᴴ = siteHom α (Cfg d r) (loc j B) := by
    have e := congrArg (Kpz.Rows.thA j) hB
    rwa [map_mul,map_mul,thA_aux,thA_site,thA_conjTranspose] at e
  -- `auxHom A = Gᴴ * siteHom (loc j B) * G`
  have ha : auxHom α (Cfg d r) A = Gᴴ * siteHom α (Cfg d r) (loc j B) * G := by
    rw [← hm]
    simp only [← Matrix.mul_assoc]
    rw [h₁,Matrix.one_mul,Matrix.mul_assoc,h₁,Matrix.mul_one]
  rw [ha]
  have hc := (h B).eq
  change Gᴴ * Z * G * (Gᴴ * siteHom α (Cfg d r) (loc j B) * G) =
    Gᴴ * siteHom α (Cfg d r) (loc j B) * G * (Gᴴ * Z * G)
  calc
    _ = Gᴴ * (Z * siteHom α (Cfg d r) (loc j B)) * G := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc G Gᴴ,h₂,Matrix.one_mul]
    _ = Gᴴ * (siteHom α (Cfg d r) (loc j B) * Z) * G := by rw [hc]
    _ = _ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc G Gᴴ,h₂,Matrix.one_mul]

section Norms

variable [NeZero d]

omit [Nonempty α] [NeZero d] in
lemma norm_thA_le (j : Fin r) (X : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ‖Kpz.Rows.thA j X‖ ≤ ‖X‖ := by
  let F : Matrix (α × Fin d) (α × Fin d) ℂ →⋆ₐ[ℂ] Matrix (α × Cfg d r) (α × Cfg d r) ℂ :=
    { Kpz.Rows.thA j with map_star' := fun X => thA_conjTranspose j X }
  exact NonUnitalStarAlgHom.norm_apply_le F X

lemma norm_conj_le {ι : Type} [Fintype ι] [DecidableEq ι] {u S : Matrix ι ι ℂ}
    (hu : uᴴ * u = 1) : ‖uᴴ * S * u‖ ≤ ‖S‖ := by
  by_cases hι : Nonempty ι
  · have h₁ := norm_unitary hu
    have h₂ : ‖uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose,h₁]
    calc
      _ ≤ ‖uᴴ * S‖ * ‖u‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖uᴴ‖ * ‖S‖ * ‖u‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ = _ := by rw [h₁,h₂,one_mul,mul_one]
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [Subsingleton.elim (uᴴ * S * u) S]

/-- Conjugation by a unitary close to the identity changes an operator by little. -/
lemma conj_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] {w S : Matrix ι ι ℂ}
    (hw : wᴴ * w = 1) : ‖wᴴ * S * w - S‖ ≤ 2 * ‖w - 1‖ * ‖S‖ := by
  by_cases hι : Nonempty ι
  · have h₁ := norm_unitary hw
    have h₂ : ‖wᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose,h₁]
    have h₃ : ‖wᴴ - 1‖ = ‖w - 1‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose (w - 1),conjTranspose_sub,conjTranspose_one]
    have he : wᴴ * S * w - S = wᴴ * S * (w - 1) + (wᴴ - 1) * S := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.one_mul]; abel
    rw [he]
    calc
      _ ≤ ‖wᴴ * S * (w - 1)‖ + ‖(wᴴ - 1) * S‖ := norm_add_le _ _
      _ ≤ ‖wᴴ‖ * ‖S‖ * ‖w - 1‖ + ‖wᴴ - 1‖ * ‖S‖ := by
          gcongr
          · exact (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          · exact Matrix.l2_opNorm_mul _ _
      _ = _ := by rw [h₂,h₃]; ring
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    rw [Subsingleton.elim (wᴴ * S * w - S) 0,norm_zero]
    positivity

end Norms

section Tail

variable [NeZero d] (G G₀ : Gate α d)

omit [Nonempty α] [NeZero d] in
lemma rg_split (j : Fin r) :
    G.Rg j = G₀.Rg j * Kpz.Rows.thA j (G₀.Rᴴ * G.R) := by
  rw [Gate.Rg,Gate.Rg,← map_mul,← Matrix.mul_assoc,G₀.unit_right,Matrix.one_mul]

omit [Nonempty α] [NeZero d] in
lemma split_unit : (G₀.Rᴴ * G.R)ᴴ * (G₀.Rᴴ * G.R) = 1 := by
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc G₀.R,
    G₀.unit_right,Matrix.one_mul,G.unit_left]

lemma split_sub : ‖G₀.Rᴴ * G.R - 1‖ ≤ ‖G.R - G₀.R‖ := by
  have e : G₀.Rᴴ * G.R - 1 = G₀.Rᴴ * (G.R - G₀.R) := by
    rw [Matrix.mul_sub,G₀.unit_left]
  rw [e]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  have h := norm_unitary G₀.unit_left
  rw [Matrix.l2_opNorm_conjTranspose,h,one_mul]

/-- One exchange step: the part moved off the register, and a remainder of relative size `2ε`
which still acts as the identity on the sites not yet swept. -/
lemma step (h₀ : Exchanges G₀.R) {j : Fin r} {Z : Matrix (α × Cfg d r) (α × Cfg d r) ℂ}
    (hj : Idle j Z) :
    let S := (G₀.Rg j)ᴴ * Z * G₀.Rg j
    S = siteHom α (Cfg d r) (ptrA S) ∧
      ‖(G.Rg j)ᴴ * Z * G.Rg j - S‖ ≤ 2 * ‖G.R - G₀.R‖ * ‖Z‖ := by
  intro S
  refine ⟨eq_site (moved_aux h₀ G₀.unit_left G₀.unit_right hj),?_⟩
  set W := Kpz.Rows.thA j (G₀.Rᴴ * G.R)
  have hW : Wᴴ * W = 1 := by
    rw [← thA_conjTranspose,← map_mul,split_unit,map_one]
  have he : (G.Rg j)ᴴ * Z * G.Rg j = Wᴴ * S * W := by
    rw [rg_split G G₀,conjTranspose_mul]
    simp only [S,W,Matrix.mul_assoc]
  rw [he]
  refine (conj_sub_le hW).trans ?_
  have h₁ : ‖W - 1‖ ≤ ‖G.R - G₀.R‖ := by
    have e : W - 1 = Kpz.Rows.thA j (G₀.Rᴴ * G.R - 1) := by rw [map_sub,map_one]
    rw [e]
    exact (norm_thA_le j _).trans (split_sub G G₀)
  have h₂ : ‖S‖ ≤ ‖Z‖ := norm_conj_le (G₀.Rg_unitary j).1
  have h₃ := norm_nonneg (W - 1)
  calc
    _ ≤ 2 * ‖G.R - G₀.R‖ * ‖S‖ := by gcongr
    _ ≤ _ := by gcongr

omit [NeZero d] in
lemma conj_of_commute {ι : Type} [Fintype ι] [DecidableEq ι] {U X : Matrix ι ι ℂ}
    (hc : Commute X U) (hu : Uᴴ * U = 1) : Uᴴ * X * U = X := by
  rw [Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc,hu,Matrix.one_mul]

end Tail

end Kpz.ThermalPressure.Origin
