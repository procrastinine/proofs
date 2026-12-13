import Gacs.BackwardBound
import Gacs.SpinLaw

/-!
# A weight until two configurations agree

Before a pair reaches the diagonal, reads suppress every difference at
rate at least `r`. Returning from two or more flips therefore costs
order `(h/r)²`, even over an arbitrarily long observation window.
-/

open Finset

noncomputable section

namespace Gacs.Readout

variable {X I R : Type*} [Fintype X] [Fintype I] [Fintype R]
  [DecidableEq X] [DecidableEq I] {h r : ℝ}

def depth (h r : ℝ) (A : Finset I) : ℝ :=
  if A = ∅ then 1 else if A.card = 1 then 4*h/r else 32*h^2/r^2

omit [Fintype I] in
theorem depth_pos (hh : 0 < h) (hr : 0 < r) (A : Finset I) : 0 < depth h r A := by
  unfold depth
  split_ifs <;> positivity

omit [Fintype I] in
@[simp] theorem depth_zero (h r : ℝ) : depth h r (∅ : Finset I) = 1 := by simp [depth]

omit [Fintype I] in
@[simp] theorem depth_one (h r : ℝ) (i : I) : depth h r {i} = 4*h/r := by simp [depth]

omit [Fintype I] in
theorem depth_many (h r : ℝ) {A : Finset I} (ha : 2 ≤ A.card) :
    depth h r A = 32*h^2/r^2 := by
  have he : A ≠ ∅ := by intro he; simp [he] at ha
  simp [depth,he,show A.card ≠ 1 by omega]

theorem depth_down (hh : 0 < h) (hr : 0 < r) {A : Finset I} (ha : 2 ≤ A.card) :
    (∑ i : I, 2*h * depth h r (toggle i A)) ≤
      4*h * (4*h/r) + Fintype.card I * (2*h * (32*h^2/r^2)) := by
  let d := fun i => 2*h * depth h r (toggle i A)
  let c := 2*h * (32*h^2/r^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have ho (i : I) (hi : i ∉ A) : d i = c := by
    unfold d c toggle
    rw [ite_eq_right hi,depth_many _ _ (by rw [card_insert_of_notMem hi];omega)]
  by_cases he : A.card = 2
  · rw [← sum_sdiff (subset_univ A),add_comm]
    apply add_le_add
    · have hi (i : I) (hi : i ∈ A) :
          2*h * depth h r (toggle i A) = 2*h * (4*h/r) := by
        have hx : (A.erase i).card = 1 := by rw [card_erase_of_mem hi,he]
        obtain ⟨j,hj⟩ := card_eq_one.mp hx
        rw [toggle,ite_eq_left hi,hj,depth_one]
      rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,he]
      push_cast
      exact le_of_eq (by ring)
    · change ∑ i ∈ univ \ A, d i ≤ _ * c
      rw [sum_congr rfl (fun i hi => ho i (mem_sdiff.mp hi).2),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) hc
  · have hu (i : I) : d i = c := by
      by_cases hi : i ∈ A
      · unfold d c toggle
        rw [ite_eq_left hi,depth_many _ _ (by rw [card_erase_of_mem hi]; omega)]
      exact ho i hi
    change ∑ i, d i ≤ _ + _ * c
    simp_rw [hu,sum_const,card_univ,nsmul_eq_mul]
    exact le_add_of_nonneg_left (by positivity)

theorem depth_bound (hh : 0 < h) (hr : 0 < r)
    (hs : 4*(Fintype.card I:ℝ)*h ≤ r) {A : Finset I} (ha : A ≠ ∅) :
    (∑ i : I, 2*h * depth h r (toggle i A)) ≤ r * depth h r A := by
  by_cases hc : A.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
    rw [← add_sum_erase _ _ (mem_univ i), toggle_singleton_self,depth_zero,depth_one]
    let c := 32*h^2/r^2
    have hu (j : I) (hj : j ∈ univ.erase i) :
        2*h * depth h r (toggle j {i}) = 2*h*c := by
      have he := (mem_erase.mp hj).1
      simp [toggle_singleton he,depth,c,he]
    rw [sum_congr rfl hu,sum_const,nsmul_eq_mul]
    have hn : 1 ≤ (Fintype.card I:ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨i⟩)
    have hk : ((univ.erase i).card : ℝ) = Fintype.card I - (1:ℝ) := by
      rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by exact_mod_cast hn)]
      simp
    have ht : ((Fintype.card I:ℝ) - 1) * c ≤ 1 := by
      unfold c
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < r^2),one_mul]
      have hj : 2*((Fintype.card I:ℝ)-1) ≤ (Fintype.card I:ℝ)^2 := by
        nlinarith [sq_nonneg ((Fintype.card I:ℝ)-1)]
      nlinarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg h),
        pow_le_pow_left₀ (by positivity) hs 2]
    rw [hk,show r*(4*h/r) = 4*h by field_simp]
    nlinarith [mul_le_mul_of_nonneg_left ht hh.le]
  have hm : 2 ≤ A.card := by have := card_pos.mpr (nonempty_iff_ne_empty.mpr ha); omega
  apply (depth_down hh hr hm).trans
  rw [depth_many h r hm]
  calc
    _ = (r/2 + 2*Fintype.card I*h) * (32*h^2/r^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

namespace Model

def price (h r : ℝ) (a : Entry X I) : ℝ := depth h r a.1

omit [Fintype X] [Fintype I] [DecidableEq X] in
theorem price_pos (hh : 0 < h) (hr : 0 < r) (e : Entry X I) :
    0 < price h r e := depth_pos hh hr _

omit [Fintype X] [Fintype I] [DecidableEq X] in
theorem price_nn (hh : 0 < h) (hr : 0 < r) (e : Entry X I) :
    0 ≤ price h r e := (price_pos hh hr e).le

variable (m : Model X I R)

theorem price_kick (hh : 0 < h) (hr : 0 < r) (e : Entry X I) (i : I) :
    mass (price h r) (m.kick i e) ≤ 2 * depth h r (toggle i e.1) := by
  rw [kick,mass_scale,norm_neg,Complex.norm_I,one_mul]
  apply (mass_sub (price_nn hh hr) ..).trans
  simp [price,two_mul]

theorem price_column (hh : 0 < h) (hr : 0 < r) (hs : 4*(Fintype.card I:ℝ)*h ≤ r)
    (a : Entry X I) (ha : a.1 ≠ ∅) (hl : r ≤ m.loss a.1) :
    mass (price h r) (m.generator h (atom a) + (Fintype.card R : ℝ) • atom a)
      ≤ (Fintype.card R : ℝ) * price h r a := by
  rw [evolve_atom,Finset.smul_sum]
  refine (mass_add (price_nn hh hr) ..).trans ?_
  have hj : mass (price h r) (m.jump a) ≤ (m.keep a.1).card * price h r a := by
    unfold jump
    apply (mass_sum (price_nn hh hr) ..).trans
    simp [price]
  have hk : mass (price h r) (∑ i, h • m.kick i a) ≤ r * price h r a := by
    apply (mass_sum (price_nn hh hr) ..).trans
    apply le_trans _ (depth_bound hh hr hs ha)
    apply sum_le_sum
    intro i _
    rw [mass_smul _ _ hh.le]
    exact (mul_le_mul_of_nonneg_left (m.price_kick hh hr a i) hh.le).trans_eq (by ring)
  apply (add_le_add hj hk).trans
  rw [← add_mul]
  unfold loss at hl
  exact mul_le_mul_of_nonneg_right (by linarith) (price_nn hh hr _)

def read : State X I →ₗ[ℂ] Vec X where
  toFun u x := u (∅,x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype I] in
theorem read_atom (e : Entry X I) :
    read (atom e) = if e.1 = ∅ then atom e.2 else 0 := by
  rcases e with ⟨A,x⟩
  funext y
  by_cases h : A = ∅
  · subst A; simp [read,atom,Pi.single_apply]
  · simp [read,atom,h,Ne.symm h]

end Model

namespace Spins

variable {S : Type*} [Fintype S] [DecidableEq S] (s : Spins S I)

theorem read_law (h : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : Config S) :
    Law (Model.read (evolution (s.model.generator h) (Model.plain x) t)) := by
  rw [show Model.read (evolution (s.model.generator h) (Model.plain x) t) =
      diagonal (evolution (s.lindblad h) (atom (x,x)) t) from
    funext fun a => (s.diagonal_evolve h x a t).symm]
  exact s.law h ht x

theorem future (hh : 0 < h) (hr : 0 < r) (hs : 4*(Fintype.card I:ℝ)*h ≤ r)
    (hl : ∀ A, A ≠ ∅ → r ≤ s.model.loss A) {t : ℝ} (ht : 0 ≤ t)
    (v : Model.State (Config S) I) :
    size (Model.read (evolution (s.model.generator h) v t)) ≤ mass (Model.price h r) v := by
  let L := s.model.generator h
  let F := Model.read (X := Config S) (I := I)
  change size ((F.comp (flow L t)) v) ≤ _
  rw [← one_mul (mass _ _)]
  apply size_linear
  intro e
  rw [one_mul]
  apply pullback_bound L F (c := Fintype.card S) (by positivity) ht (Model.price_pos hh hr) _ _ e
  · intro a
    unfold F
    rw [Model.read_atom]
    split
    · rename_i ha
      simp [size,Model.price,ha]
    · simpa [size] using (Model.price_nn hh hr a)
  · rintro ⟨A,x⟩
    by_cases ha : A = ∅
    · subst A
      left
      intro u hu
      change size (Model.read (evolution (s.model.generator h) (Model.plain x) u)) ≤ _
      rw [size_eq,(s.read_law h hu x).sum_norm]
      simp [Model.price]
    · exact Or.inr (s.model.price_column hh hr hs (A,x) ha (hl _ ha))

end Spins

end Gacs.Readout
