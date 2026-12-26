import Kpz.ThermalCorrected.AmplitudeBounds

/-!
# Blocks of registers on separated scales

The registers are divided into a fixed number of blocks. All registers of one block have the same size, and the sizes of consecutive blocks differ by a power of a large base. For a
suitable matrix between the registers, every block decreases the averaged amplitudes by a power of the base.
-/

noncomputable section
open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.ThermalCurrent.Laurent.Powers (copies spacing)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The list of blocks. A register is given by its block and its number in the block. -/
def blocks (M K : ℕ) : List (List (Fin M × Fin K)) := (List.finRange M).map fun j => (List.finRange K).map (Prod.mk j)

/-- The size of the registers of a block. -/
def blockSize (A b : ℕ) {M K : ℕ} (i : Fin M × Fin K) : ℕ := b^((A+2)*(i.1.val+2))

section Blocks
variable {M K : ℕ}

theorem blocks_length : (blocks M K).length = M := by rw [blocks,List.length_map,List.length_finRange]

theorem blocks_width {T : List (Fin M × Fin K)} (hT : T ∈ blocks M K) : T.length = K := by
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp hT
  rw [List.length_map,List.length_finRange]

theorem blocks_level {T : List (Fin M × Fin K)} (hT : T ∈ blocks M K) : ∃ j : Fin M, ∀ i ∈ T, i.1 = j := by
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp hT
  refine ⟨j,fun i hi => ?_⟩
  obtain ⟨k,-,rfl⟩ := List.mem_map.mp hi
  rfl

theorem blocks_order : (blocks M K).Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', i.1 < j.1 := by
  refine List.pairwise_map.mpr ((List.pairwise_lt_finRange M).imp fun {j j'} h i hi k hk => ?_)
  obtain ⟨x,-,rfl⟩ := List.mem_map.mp hi
  obtain ⟨y,-,rfl⟩ := List.mem_map.mp hk
  exact h

theorem blocks_nodup : (blocks M K).flatten.Nodup := by
  refine List.nodup_flatten.mpr ⟨fun T hT => ?_,blocks_order.imp fun {T T'} h i hi hi' => (h i hi i hi').false⟩
  obtain ⟨j,-,rfl⟩ := List.mem_map.mp hT
  exact (List.nodup_finRange K).map fun x y h => (Prod.mk.inj h).2

/-- The last blocks contain the largest registers. -/
theorem suffix_level {L : List (List (Fin M × Fin K))} (h : L <:+ blocks M K) {i : Fin M × Fin K} (hi : i ∈ L.flatten) : M ≤ i.1.val+L.length := by
  obtain ⟨T,hT,hi⟩ := List.mem_flatten.mp hi
  obtain ⟨L₀,h₀⟩ := h
  have hl : L₀.length+L.length = M := by rw [← List.length_append,h₀,blocks_length]
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hT
  have h₁ : L[k] = (blocks M K)[L₀.length+k]'(by rw [blocks_length]; omega) := by
    simp only [← h₀]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  rw [h₁] at hi
  simp only [blocks,List.getElem_map,List.getElem_finRange] at hi
  obtain ⟨x,-,rfl⟩ := List.mem_map.mp hi
  simp only [Fin.val_cast]
  omega

end Blocks

section Network
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The blocks satisfy the condition on the scales. -/
theorem blocks_schedule {A b M : ℕ} (hb : 1 ≤ b) (R : Registers Ω (Fin M × Fin (copies A b))) (hR : R.size = blockSize A b) {L : List (List (Fin M × Fin (copies A b)))}
    (hL : L <:+ blocks M (copies A b)) : Schedule (spacing A b) (copies A b) (L.map (List.map R.slot)) where
  separated := by
    rw [← List.map_flatten]
    exact R.slot_separated (blocks_nodup.sublist hL.sublist.flatten)
  width B hB := by
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hB
    rw [List.length_map]
    exact blocks_width (hL.subset hT)
  single B hB := by
    obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hB
    obtain ⟨j,hj⟩ := blocks_level (hL.subset hT)
    refine ⟨b^((A+2)*(j.val+2)),Nat.one_le_pow _ _ hb,fun x hx => ?_⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    change R.size i = _
    rw [hR,blockSize,hj i hi]
  growth := by
    refine List.pairwise_map.mpr ((blocks_order.sublist hL.sublist).imp fun {T T'} h x hx y hy => ?_)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have h₁ : i.1.val < j.1.val := h i hi j hj
    change spacing A b*R.size i ≤ R.size j
    rw [hR,blockSize,blockSize,spacing,← pow_add]
    exact Nat.pow_le_pow_right hb (by nlinarith)

/-- One matrix between the registers makes the averaged amplitudes small after any number of blocks. -/
theorem exists_network (A M : ℕ) (a : Fin 3) (u₀ : ℝ) : ∃ V : Network HalfSpin.rows, u₀ ≤ V.u ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : ℕ in atTop,
    ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (R : Registers Ω (Fin M × Fin (copies A b))), R.size = blockSize A b →
      ∀ L, L <:+ blocks M (copies A b) → ∀ i l, normalizedHS (R.amplitude V (component a) L i l) ≤ C/(b:ℝ)^(A*L.length) := by
  obtain ⟨V,hV,h⟩ := Network.raw_bound HalfSpin.rows (by norm_num) (χ:=4) (by norm_num) 1 A M (P:=fun u => u₀ ≤ u) (eventually_ge_atTop u₀)
  obtain ⟨C,hC,hr⟩ := h (component a) (component_lap a)
  refine ⟨V,hV,2*C,by positivity,?_⟩
  filter_upwards [hr,eventually_ge_atTop 1] with b hb hb₁ Ω _ _ _ R hR L hL i l
  have hl : (L.map (List.map R.slot)).length = L.length := List.length_map _
  have h₁ := hb _ (blocks_schedule hb₁ R hR hL) (by rw [hl]; exact hL.length_le.trans blocks_length.le)
  rw [hl] at h₁
  calc _ ≤ 2*normalizedHS (V.raw (component a) (L.map (List.map R.slot))) := amplitude_size R V _ L i l
    _ ≤ 2*(C/(b:ℝ)^(A*L.length)) := by gcongr
    _ = _ := by ring

end Network

end Kpz.ThermalCorrected
