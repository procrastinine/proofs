module

public import Mbl.Jacobi.FieldTest
public import Mbl.Jacobi.ResponseTrace

/-!
# Physical field bounds imply the direct resolvent tests

Label the first derivative by the second prescribed site and retain
at least one copy of the first prescribed site. One exceptional label
is available for an arbitrary potential or bond.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped ContDiff

namespace Mbl.Jacobi.FieldTest

open Probability Probability.Jet

variable {n : ℕ} {A : Chain n} {I : Type*} [Fintype I] [DecidableEq I]
    {P : SpectralBlock I (Fin n)} {d : Fin n → ℝ} {u v ξ : I → ℝ} {F : (I → ℝ) → ℝ}
    {R : Type*} [CommRing R] [Algebra ℝ R]
    {K b : ℝ} {q k : ℕ} {x y : Fin n} {S : Modes A} (G : Poles S.e d R)

private lemma remove_factor {a z r : ℝ} (ha : 1 ≤ a) (h : |a*z| ≤ r) : |z| ≤ r := by
  rw [abs_mul] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (ha.trans (le_abs_self _))).trans h

lemma repeated (h : FieldTest P x y u v K)
    (hA : P.H ξ = A.matrix.map Complex.ofReal) (he : P.levels ξ = S.e)
    (hs : Function.Injective S.e) (ho : Isolated P d u v ξ F)
    (hf : ContDiffAt ℝ (↑(q+2 : ℕ)) F ξ) (hb : 0 ≤ b) (ht : Flat F ξ q b)
    (hk : k < q) :
    |G.L ((S.full G).factor (site x) (site y) k)| ≤ K ^ (q+2) * b := by
  let a : Fin (k+2) := ⟨0,by omega⟩
  let c : Fin (k+2) := ⟨1,by omega⟩
  have hca : c ≠ a := by intro he; exact Nat.one_ne_zero (congrArg Fin.val he)
  let w := fun i => if i = a then v else u
  let C := fun i => if i = a then Matrix.single y y (1:ℝ) else Matrix.single x x 1
  have hw (i) : fieldSize (w i) ≤ K := by unfold w; split; exact h.second_size; exact h.first_size
  have hC (i) : P.direction (w i) = (C i).map Complex.ofReal := by
    unfold w C
    split
    · exact h.second
    · exact h.first
  obtain ⟨p,hp,hc,hh⟩ := h.jets hA he hs ho hf hb ht (by omega : 2 ≤ k+2) (by omega)
    w ⟨c,ite_eq_right hca⟩ ⟨a,ite_eq_left rfl⟩ hw C hC
  let T := univ.erase a
  have ha : a ∉ T := notMem_erase _ _
  have hx (l) (hl : l ∈ T) : C l = Matrix.single x x 1 := ite_eq_right (mem_erase.mp hl).1
  have hc' : T.card = k+1 := by simp [T,card_erase_of_mem]
  have hf' := S.energy_repeated G p hs hp hc ha (y := y) (ite_eq_left rfl) hx hc'
  rw [show insert a T = univ from insert_erase (mem_univ a)] at hf'
  rw [hf'] at hh
  exact remove_factor (by exact_mod_cast Nat.factorial_pos (k+1)) hh

lemma varied (h : FieldTest P x y u v K)
    (hA : P.H ξ = A.matrix.map Complex.ofReal) (he : P.levels ξ = S.e)
    (hs : Function.Injective S.e) (ho : Isolated P d u v ξ F)
    (hf : ContDiffAt ℝ (↑(q+2 : ℕ)) F ξ) (hb : 0 ≤ b) (ht : Flat F ξ q b)
    (hk : k < q) (i j : Fin n) (hij : i = j ∨ site j = site i + 1) :
    |(S.full G).response G.L (site x) (site y) k (site i) (site j)| ≤ K ^ (q+2) * b := by
  let V := if i = j then Matrix.single i i (1:ℝ) else Matrix.single i j 1 + Matrix.single j i 1
  have hv : ∃ z, fieldSize z ≤ K ∧ P.direction z = V.map Complex.ofReal := by
    unfold V
    split
    · exact h.potential i
    · exact h.hopping i j (hij.resolve_left (by assumption))
  obtain ⟨z,hz,hz'⟩ := hv
  let a : Fin (k+3) := ⟨0,by omega⟩
  let c : Fin (k+3) := ⟨1,by omega⟩
  let e : Fin (k+3) := ⟨2,by omega⟩
  have hca : c ≠ a := by intro he; exact Nat.one_ne_zero (congrArg Fin.val he)
  have hea : e ≠ a := by intro he; exact (by decide : (2:ℕ) ≠ 0) (congrArg Fin.val he)
  have hec : e ≠ c := by intro he; exact (by decide : (2:ℕ) ≠ 1) (congrArg Fin.val he)
  let w := fun l => if l = a then v else if l = c then z else u
  let C := fun l => if l = a then Matrix.single y y (1:ℝ) else if l = c then V else Matrix.single x x 1
  have hw (l) : fieldSize (w l) ≤ K := by
    unfold w
    split
    · exact h.second_size
    · split; exact hz; exact h.first_size
  have hC (l) : P.direction (w l) = (C l).map Complex.ofReal := by
    unfold w C
    split
    · exact h.second
    · split; exact hz'; exact h.first
  obtain ⟨p,hp,hc,hh⟩ := h.jets hA he hs ho hf hb ht (by omega : 2 ≤ k+3) (by omega)
    w ⟨e,by simp [w,hea,hec]⟩ ⟨a,ite_eq_left rfl⟩ hw C hC
  let T := univ.erase a
  have ha : a ∉ T := notMem_erase _ _
  have hy : C a = Matrix.single y y 1 := ite_eq_left rfl
  have hc' : c ∈ T := mem_erase.mpr ⟨hca, mem_univ _⟩
  have hx (l) (hl : l ∈ T) (hn : l ≠ c) : C l = Matrix.single x x 1 := by
    simp only [C, ite_eq_right (mem_erase.mp hl).1, ite_eq_right hn]
  have hT : (T.erase c).card = k+1 := by
    rw [card_erase_of_mem hc']
    simp [T, card_erase_of_mem]
  have hv' : C c = V := by simp [C, hca]
  have hfac : (1:ℝ) ≤ (Nat.factorial (k+1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
  rw [← show insert a T = univ from insert_erase (mem_univ a)] at hh
  by_cases hij : i = j
  · have hv'' : C c = Matrix.single i i 1 := hv'.trans (ite_eq_left hij)
    rw [S.energy_site G p hs hp hc ha hy hc' hx hT hv''] at hh
    rw [← hij]
    exact remove_factor hfac hh
  · have hv'' : C c = Matrix.single i j 1 + Matrix.single j i 1 := hv'.trans (ite_eq_right hij)
    rw [S.energy_bond G p hs hp hc ha hy hc' hx hT hv''] at hh
    exact remove_factor (by linarith) hh

theorem tested (h : FieldTest P x y u v K)
    (hA : P.H ξ = A.matrix.map Complex.ofReal) (he : P.levels ξ = S.e)
    (hs : Function.Injective S.e) (ho : Isolated P d u v ξ F)
    (hf : ContDiffAt ℝ (↑(q+2 : ℕ)) F ξ) (hb : 0 ≤ b) (ht : Flat F ξ q b)
    {M : ℝ} (hm : Bounded A M) (k : ℕ) (hk : k < q) :
    (S.full G).Tested G.L (site x) (site y) k (M * (K ^ (q+2) * b)) := by
  have hK := zero_le_one.trans h.one
  have hl : K ^ (q+2) * b ≤ M * (K ^ (q+2) * b) :=
    le_mul_of_one_le_left (by positivity) hm.one
  refine ⟨(h.repeated G hA he hs ho hf hb ht hk).trans hl, ?_, ?_⟩
  · intro i hi hn
    obtain ⟨j,rfl⟩ := exists_site hi hn
    exact (h.varied G hA he hs ho hf hb ht hk j j (Or.inl rfl)).trans hl
  · intro i hi hn
    obtain ⟨j,hj⟩ := exists_site hi (by omega : i ≤ n)
    obtain ⟨l,hl⟩ := exists_site (by omega : 1 ≤ i+1) hn
    have hh := h.varied G hA he hs ho hf hb ht hk j l (Or.inr (by rw [hl,hj]))
    rw [hl,hj] at hh
    rw [abs_mul]
    exact mul_le_mul (hm.edge _ (by omega)) hh (abs_nonneg _) (zero_le_one.trans hm.one)

end Mbl.Jacobi.FieldTest
