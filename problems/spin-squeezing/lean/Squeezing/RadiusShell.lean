module

public import Squeezing.RadiusSpeed
public import Squeezing.RadiusLift

@[expose] public section

/-!
# Local comparison for a sum of partial torques
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

open Velocity

variable {n : ℕ} {e : Fin n ↪ Fin N} {a b : Mat n} {t : ℝ}

theorem occ_norm_one (i : Fin N) : ‖occ i‖ ≤ 1 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (add_le_add (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/2)
    (le_of_eq (norm_one (α:=Op N)))) (x_axis.site_norm i)).trans (by norm_num)

theorem occ_plus (i : Fin N) : occ i (plusX N) = 0 := by
  rw [←ket_up,occ_ket]
  simp [ThermalQuench.sgn]

theorem mix_count_norm (ha : Averages A d) (hb : Mixer B Δ K)
    (hn : ∀ i j, 0 ≤ B i j) (i : Fin N) : ‖mix B (count A) i‖ ≤ 1 :=
  mix_norm_one B i (hn i) (hb.rows i) fun j =>
    mix_norm_one A j (ha.nn j) (ha.rows j) occ_norm_one

def coupled (A B : Mat N) (a b : Mat n) (Δ : ℝ)
    (V : Space n →L[ℂ] Space N) (hv : ∀ v, ‖V v‖ ≤ ‖v‖) : Transfer n N where
  large := H (profile A B) Δ
  small := H (profile a b) Δ
  large_sym := H_symm _ _
  small_sym := H_symm _ _
  map := V
  bound := hv

namespace Transfer

variable {p : Transfer n N} {I : ℕ → Fin n → Prop} {x : ℝ}

theorem spins.occ_close {i : Fin n} (h : p.spins e t x i) :
    p.Close t (occ (e i)) (occ i) x := by
  intro v
  have he : p.distance (occ (e i)) (occ i) v t =
      -p.distance (site X (e i)) (site X i) v t := by
    simp only [distance,occ,translate_sub,translate_smul,translate_one p.large_sym,
      translate_one p.small_sym,sub_apply,smul_apply,one_apply_eq_self,map_sub,map_smul]
    abel
  rw [he,norm_neg]
  exact h x_axis _

/-- A step in the graph of averaging rows may use either an averaging
edge, its reverse or an edge between two rows. -/
structure Shell (p : Transfer n N) (e : Fin n ↪ Fin N) (A B : Mat N) (a b : Mat n)
    (I : ℕ → Fin n → Prop) : Prop where
  initial : ∀ m i, I (m+1) i → ∀ {S : Single}, Axis S → ∀ v,
    site S (e i) (p.map v) = p.map (site S i v)
  rows : ∀ m i, I (m+1) i →
    Linked e (A (e i)) (a i) ∧ Linked e (A.transpose (e i)) (a.transpose i) ∧
      Linked e (B (e i)) (b i)
  nested : ∀ m i, I (m+1) i → I m i
  neighbors : ∀ m i, I (m+1) i → ∀ j, a i j ≠ 0 ∨ a j i ≠ 0 ∨ b i j ≠ 0 → I m j

namespace Shell
variable (h : Shell p e A B a b I)
include h

theorem weaker {i : Fin n} {k m : ℕ} (hi : I k i) (hm : m ≤ k) : I m i := by
  induction k,hm using Nat.le_induction with
  | base => exact hi
  | succ k _ ih => exact ih (h.nested k i hi)

theorem between {m : ℕ} {i : Fin n} (hi : I (m+2) i) :
    Linked e ((A.transpose * B) (e i)) ((a.transpose * b) i) := by
  refine Linked.mul (h.rows _ _ hi).2.1 ?_
  exact fun j hj => (h.rows _ _ (h.neighbors _ _ hi j (Or.inr (Or.inl hj)))).2.2

theorem intermediate {m : ℕ} {i j : Fin n} (hi : I (m+2) i)
    (hj : (a.transpose * b) i j ≠ 0) : I m j := by
  rw [Matrix.mul_apply] at hj
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact h.neighbors _ _ (h.neighbors _ _ hi k (Or.inr (Or.inl (left_ne_zero_of_mul hk))))
    j (Or.inr (Or.inr (right_ne_zero_of_mul hk)))

theorem interior : Interior p e (profile A B) (profile a b) (fun m => I (3*m)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro m i hi S hs
    exact h.initial (3*m) i (h.weaker hi (by omega)) hs
  · intro m i hi
    have hi' : I (3*m+1+2) i := h.weaker hi (by omega)
    unfold profile
    refine Linked.mul (h.between hi') ?_
    intro j hj
    exact (h.rows _ _ (h.intermediate hi' hj)).1
  · intro m i hi
    exact h.weaker hi (by omega)
  intro m i hi j hj
  have hi' : I (3*m+1+2) i := h.weaker hi (by omega)
  rw [profile,Matrix.mul_apply] at hj
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  exact h.neighbors _ _ (h.intermediate hi' (left_ne_zero_of_mul hk)) j
    (Or.inl (right_ne_zero_of_mul hk))

theorem piece_close (hA : Averages A d) (hB : Mixer B Δ K) (hN : ∀ i j, 0 ≤ B i j)
    (ha : Averages a d) (hb : Mixer b Δ K) (hn : ∀ i j, 0 ≤ b i j)
    (hl : p.large = H (profile A B) Δ) (hr : p.small = H (profile a b) Δ)
    {m : ℕ} {i : Fin n} (hi : I (3*m+2) i) (ht : 0 ≤ t) :
    p.Close t (piece A B Δ (e i)) (piece a b Δ i) (4*K*envelope (16*K) m t) := by
  let u := envelope (16*K) m t
  have hu : 0 ≤ u := envelope_nonneg _ _ _
  have hp (j : Fin n) (hj : I (3*m) j) : p.spins e t u j :=
    propagation h.interior (profile_markov hA hB hN) (profile_markov ha hb hn)
      hl hr hb.one hb.anisotropy m j hj t ht
  have hz : p.Close t (field A Z (e i)) (field a Z i) u :=
    mix_close (f:=site Z) (g:=site Z) (h.rows _ _ hi).1 (ha.nn i) (ha.rows i)
      fun j hj => hp j (h.nested _ _ (h.neighbors _ _ hi j (Or.inl hj))) z_axis
  have hc : p.Close t (mix B (count A) (e i)) (mix b (count a) i) u := by
    refine mix_close (h.rows _ _ hi).2.2 (hn i) (hb.rows i) ?_
    intro j hj
    have hj' := h.neighbors _ _ hi j (Or.inr (Or.inr hj))
    exact mix_close (f:=occ) (g:=occ) (h.rows _ _ hj').1 (ha.nn j) (ha.rows j)
      fun k hk => spins.occ_close (hp k (h.neighbors _ _ hj' k (Or.inl hk)))
  have h1 := hz.mul hc hu (mix_norm_one A _ (hA.nn _) (hA.rows _) (site_norm_one z_axis))
    (mix_count_norm ha hb hn _)
  have h2 := hc.mul hz hu (mix_count_norm hA hB hN _)
    (mix_norm_one a _ (ha.nn _) (ha.rows _) (site_norm_one z_axis))
  refine (((h1.add h2).smul (velocity Δ:ℂ)).neg).mono ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb.velocity_pos]
  change velocity Δ*(u+u+(u+u)) ≤ 4*K*u
  linarith only [mul_le_mul_of_nonneg_right hb.velocity_le hu]

end Shell
end Transfer
end Squeezing.Radius
