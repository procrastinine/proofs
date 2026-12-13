module

public import Quench.Potts.Torus.SquareChart
public import Quench.Potts.Torus.SquareRandomCluster
public import Quench.Three.Slit.Boundary
public import Quench.FK.Reach

/-!
# From the free slit square to the full torus

The disjoint ordinary-coordinate boundaries fit simultaneously on the
torus. Domain monotonicity places their connection estimates beneath
the torus probabilities. Only a bounded factor is lost by restricting
the sum to even vertices.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open FK Three.Slit
open Three (Colour)

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem slit_bound {l : ℤ} (hl : 0 < l) (hm : 2*l < m) (hn : 2*l < n) :
    R ≤ ∑ p ∈ shell l, prob Colour (location m n p.1 p.2) := by
  let S := chart hl hm hn
  refine S.boundary.trans (sum_le_sum fun p _ => ?_)
  have he : S.site 0 0 = even 0 0 := location_zero m n
  rw [Chart.prob,he]
  exact ((grid m n).model Colour).prob_subset _ (subset_univ S.edges) _

theorem total_bound {L : ℕ} (hm : 2*L < m) (hn : 2*L < n) :
    (L:ℝ)*R ≤ ∑ v : Vertex m n, prob Colour v := by
  let I₀ := Icc (1:ℤ) L
  let boxes := I₀.biUnion shell
  let φ := fun p : ℤ × ℤ => location m n p.1 p.2
  have hd : (↑I₀ : Set ℤ).PairwiseDisjoint shell := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hi hj
    exact hij ((shell_mem.mp hi).2.2.symm.trans (shell_mem.mp hj).2.2)
  have hi : Set.InjOn φ ↑boxes := by
    apply (location_inj (l := L) (by omega) (by omega)).mono
    intro p hp
    obtain ⟨l,hl,hp⟩ := mem_biUnion.mp hp
    have hu := (mem_Icc.mp hl).2
    obtain ⟨h₁,h₂,_⟩ := shell_mem.mp hp
    simp only [mem_coe,mem_product,mem_I] at *
    omega
  have hv : (I₀.card:ℝ) = L := by
    have : I₀.card = L := by rw [show I₀ = Icc (1:ℤ) L from rfl,Int.card_Icc]; omega
    exact_mod_cast this
  have h : (∑ _i ∈ I₀, R) ≤ ∑ l ∈ I₀, ∑ p ∈ shell l, prob Colour (φ p) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    exact slit_bound (by omega) (by omega) (by omega)
  rw [sum_const,nsmul_eq_mul,hv,← sum_biUnion hd,← sum_image hi] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => (((grid m n).model Colour).prob_mem _ _ _).1))

theorem odd_bound (i : Fin m) (j : Fin n) :
    prob Colour (odd i j) ≤ (1+R) * prob Colour (even i j) := by
  let P := (grid m n).model Colour
  let e := (even i j,false)
  have he := P.prob_edge ⊥ (mem_univ e)
  have hf : P.prob ⊥ univ (P.ends e) = P.prob ⊥ univ (odd i j,even i j) :=
    P.prob_symm _ _ _ _
  have ho : P.odds e = R := by simp [P,Grid.model,R,q,Colour]
  have hq : P.q = 3 := by simp [P,Grid.model,q,Colour]
  rw [hf,ho,hq] at he
  have h := (mul_le_mul_of_nonneg_left he (P.prob_mem ⊥ univ (even 0 0, odd i j)).1).trans
    (P.prob_chain _ _ _ _ _)
  have he' : R/(3+R) = (1+R)⁻¹ := by
    have := R_pos
    field_simp
    nlinarith [R_sq]
  rw [he', ← div_eq_mul_inv, div_le_iff₀ (add_pos one_pos R_pos), mul_comm _ (1+R)] at h
  exact h

theorem even_bound {L : ℕ} (hm : 2*L < m) (hn : 2*L < n) :
    (L:ℝ)*R ≤ (2+R) * ∑ i : Fin m, ∑ j : Fin n, prob Colour (even i j) := by
  refine (total_bound hm hn).trans ?_
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun j _ => odd_bound (m := m) (n := n) i j
  simp only [← Finset.mul_sum] at h
  simp only [odd,even] at h ⊢
  linarith

end Quench.Potts.SpinTorus
