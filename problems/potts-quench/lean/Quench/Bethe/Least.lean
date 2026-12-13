module

public import Quench.Bethe.Intertwine

/-!
# The lowest two four-state Potts energies from half-filled arrow chains

The two boundary conditions are periodic and antiperiodic for a
single down-arrow hop. The first energy above the periodic ground
state is the absolute ground energy of the antiperiodic half-filled
chain. The other flip parity cannot lower this energy.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

variable [NeZero n] {a b e : ℝ} {s : Bit}

private theorem in_levels {I : Type*} [Fintype I] {M : Matrix I I ℝ} {v : I → ℝ}
    (hv : v ≠ 0) (he : M *ᵥ v = e • v) : e ∈ realLevels M :=
  ⟨fun x => (v x:ℂ),fun h => hv (funext fun i => congrArg Complex.re (congrFun h i)),complexify he⟩

theorem colour_positive (h : IsLeast (realLevels (colourChain n s)) e) :
    ∃ v : Spin n → ℝ, (∀ x, 0 < v x) ∧ colourChain n s *ᵥ v = e • v := by
  let P := FK.Network.uniform (finRotate n)
  let k := shifts n s
  obtain ⟨F⟩ := lowest_exists (P := P) (ring_connected n) (total k)
  have he : colourChain n s = edgeHamiltonian P k := twisted_eq _ _
  rw [he] at h ⊢
  have hu := h.unique (F.edge_minimum (k := k))
  refine ⟨F.v ∘ source P k,fun x => F.pos _,?_⟩
  rw [hu,edgeHamiltonian,sub_mulVec,smul_mulVec,one_mulVec,F.edge,sub_smul,sub_sub_cancel]

theorem lift_least (h : IsLeast (realLevels (colourChain n s)) e) :
    e ∈ realLevels (arrowChain n s) := by
  obtain ⟨v,hv,he⟩ := colour_positive h
  exact in_levels (positive hv) (from_colour he)

theorem odd_excited (h : IsLeast (realLevels (colourChain n 0)) a) {v : Spin n → ℝ}
    (hv : v ≠ 0) (hp : ∀ x, v (reverse x) = -v x)
    (he : colourChain n 0 *ᵥ v = e • v) : a < e := by
  have hl : a ≤ e := h.2 (in_levels hv he)
  refine lt_of_le_of_ne hl ?_
  rintro rfl
  let P := FK.Network.uniform (finRotate n)
  have hf : ∀ i, 0 < P.field i := fun _ => one_pos
  obtain ⟨G⟩ := P.ground_exists (C := Colour) hf
  have hm : colourChain n 0 = P.H Colour := (colour_zero n).trans
    (FK.Network.uniform_H (C := Colour) (finRotate n)).symm
  rw [hm] at h he
  have ha : a = G.energy := h.unique (ground_least G)
  rw [ha] at he
  obtain ⟨c,hc⟩ := G.simple hf he
  have hh := hp 0
  rw [hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hh
  have hz : c = 0 := (mul_eq_zero.mp
    (show c * (G.x (reverse 0)+G.x 0) = 0 by rw [mul_add,hh,neg_add_cancel])).resolve_right
      (add_pos (G.pos _) (G.pos _)).ne'
  exact hv (by rw [hc,hz,zero_smul])

theorem colour_levels (n : ℕ) [NeZero n] :
    ∃ a b : ℝ, IsLeast (realLevels (colourChain n 0)) a ∧
      IsLeast {e | a < e ∧ e ∈ realLevels (colourChain n 0)} b ∧
      IsLeast (realLevels (colourChain n 1)) b := by
  obtain ⟨a,b,ha,hb,h⟩ := twisted_energies (n := n) (by decide : 2 ≤ 4)
  rw [colour_zero]
  refine ⟨a,b,ha,hb,?_⟩
  have ht := h (shifts n 1)
  rw [mass,ite_eq_right (show seam 1 ≠ 0 by decide)] at ht
  exact ht

theorem arrow_levels (n : ℕ) [NeZero n] :
    ∃ a b : ℝ, IsLeast (realLevels (Potts.H (C := Colour) (finRotate n))) a ∧
      IsLeast {e | a < e ∧ e ∈ realLevels (Potts.H (C := Colour) (finRotate n))} b ∧
      IsLeast (realLevels (arrowChain n 0)) a ∧ IsLeast (realLevels (arrowChain n 1)) b := by
  obtain ⟨a,b,ha,hb,ht⟩ := colour_levels n
  rw [← colour_zero]
  refine ⟨a,b,ha,hb,⟨lift_least ha,?_⟩,⟨lift_least ht,?_⟩⟩
  · rintro e ⟨v,hv,he⟩
    obtain ⟨w,hw,hw'⟩ := real_part hv he
    by_cases h : (transform 0)ᵀ *ᵥ w = 0
    · have hn : (transform 1)ᵀ *ᵥ w ≠ 0 := fun h' => hw (injective h h')
      have hu := from_arrow hw' 1
      rw [zero_add] at hu
      exact hb.1.1.le.trans (ht.2 (in_levels hn hu))
    have hu := from_arrow hw' 0
    rw [add_zero] at hu
    exact ha.2 (in_levels h hu)
  rintro e ⟨v,hv,he⟩
  obtain ⟨w,hw,hw'⟩ := real_part hv he
  by_cases h : (transform 0)ᵀ *ᵥ w = 0
  · have hn : (transform 1)ᵀ *ᵥ w ≠ 0 := fun h' => hw (injective h h')
    have hu := from_arrow hw' 1
    rw [bit_twice] at hu
    exact hb.2 ⟨odd_excited ha hn (flip_odd w) hu,in_levels hn hu⟩
  have hu := from_arrow hw' 0
  rw [add_zero] at hu
  exact ht.2 (in_levels h hu)

end Quench.Bethe.Four
end
