module

public import Mbl.Heisenberg.Trees.Basic

/-!
# Encoding local spin strings

Each physical spin in a chosen cell interval costs one bit. Sites outside
the interval have the same prescribed value for every encoded string.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Span

variable {b : Grid} {I : Span} {x y : Config b.volume}

def restrict (I : Span) (x : Config b.volume) : Config (I.sites b) :=
  fun i => x ⟨i.val,(mem_sites.mp i.property).1⟩

def configCode (I : Span) (x : Config b.volume) : ℕ :=
  (Fintype.equivFin (Config (I.sites b)) (I.restrict x)).val

theorem configCode_lt (h : I.Valid b) (x : Config b.volume) :
    I.configCode x < 2^(b.B*I.len) := by
  apply lt_of_lt_of_le (Fin.isLt _)
  change Fintype.card (↥(I.sites b) → Bool) ≤ _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
  exact Nat.pow_le_pow_right (by decide) (sites_card h)

lemma mask_eq (h : I.configCode x = I.configCode y) :
    mask (I.sites b) x = mask (I.sites b) y := by
  have he : I.restrict x = I.restrict y :=
    (Fintype.equivFin _).injective (Fin.ext h)
  funext i
  by_cases hi : i.val ∈ I.sites b
  · simpa [mask,hi,restrict] using congrFun he ⟨i.val,hi⟩
  · simp [mask,hi]

theorem configCode_inj (hx : mask (I.sites b) x = x) (hy : mask (I.sites b) y = y)
    (h : I.configCode x = I.configCode y) : x = y :=
  hx.symm.trans ((mask_eq h).trans hy)

lemma mask_of_active (h : active b x ⊆ I.cells) : mask (I.sites b) x = x := by
  funext i
  by_cases hi : i.val ∈ I.sites b
  · simp [mask,hi]
  have hx : x i = false := by
    cases hk : x i with
    | false => rfl
    | true =>
      have ha := h (mem_active.mpr ⟨i,hk,rfl⟩)
      exact (hi (mem_sites.mpr ⟨i.property,mem_cells.mp ha⟩)).elim
  simp [mask,hi,hx]

lemma active_inj (hx : active b x ⊆ I.cells) (hy : active b y ⊆ I.cells)
    (h : I.configCode x = I.configCode y) : x = y :=
  configCode_inj (mask_of_active hx) (mask_of_active hy) h

end Mbl.Heisenberg.Rotation.Span
