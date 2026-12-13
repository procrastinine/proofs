import Kpz.Profile.JetNeighbours
import Kpz.Profile.WaveTodaPolynomial

/-!
# Height modes for the linearized Toda equation

We use the same height indices and boundary convention as in the
row fusion formula. Applying the ordinary type A Cartan matrix is
a centred second difference. The inverse is the discrete bridge
kernel. After multiplication by the height weights, the polynomial
solutions give one eigenvector for each degree below the rank.
-/

noncomputable section

open Matrix Finset Kpz.Profile.Cut.Jet Kpz.Profile.Scatter.Cell

namespace Kpz.Profile.Toda

variable {d : ℕ}

def weight (i : Plane d) : ℝ := (height i:ℝ) * (d - (height i:ℝ))

def generator (d : ℕ) : Matrix (Plane d) (Plane d) ℝ :=
  diagonal weight * cartan d

def bridge (d : ℕ) : Matrix (Plane d) (Plane d) ℝ :=
  Matrix.of fun i j => min (height i:ℝ) (height j) - (height i:ℝ)*height j / d

def vector (k i : Plane d) := sample d (mode d k.val) (height i)

lemma height_bound (i : Plane d) : 0 < (height i:ℝ) ∧ (height i:ℝ) < d := by
  constructor
  · exact_mod_cast height_pos i
  · exact_mod_cast height_lt i

lemma weight_pos (i : Plane d) : 0 < weight i :=
  mul_pos (height_bound i).1 (sub_pos.mpr (height_bound i).2)

theorem weight_sum (d : ℕ) :
    (∑ i : Plane d, weight i) = d * ((d:ℝ)^2-1) / 6 := by
  have h : ∀ n : ℕ, (∑ k ∈ range n, ((k:ℝ)+1) * (d-((k:ℝ)+1))) =
      (n:ℝ)*(n+1)*(3*d-(2*n+1))/6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  unfold weight height
  push_cast
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k:ℝ)+1) * (d-((k:ℝ)+1))),h]
  cases d with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one]; push_cast; ring

@[simp] theorem cartan_transpose (d : ℕ) : (cartan d)ᵀ = cartan d := by
  rw [cartan,← Matrix.transpose_map,CartanMatrix.A_transpose]

@[simp] theorem bridge_transpose (d : ℕ) : (bridge d)ᵀ = bridge d := by
  ext i j
  simp only [bridge,transpose_apply,of_apply,min_comm (height j:ℝ) _,mul_comm (height j:ℝ) _]

theorem cartan_difference (i : Plane d) (f : ℝ → ℝ) (h₀ : f 0 = 0) (hd : f d = 0) :
    (cartan d *ᵥ (fun j => f (height j))) i =
      2*f (height i) - f ((height i:ℝ)-1) - f ((height i:ℝ)+1) := by
  have he (j : Plane d) :
      cartan d i j * f (height j) =
      (if i = j then 2 * f (height j) else 0) -
        (if j.val+1 = i.val ∨ i.val+1 = j.val then f (height j) else 0) := by
    by_cases hij : i = j
    · subst j
      simp [cartan,CartanMatrix.A]
    · by_cases hn : j.val+1 = i.val ∨ i.val+1 = j.val
      · simp [cartan,CartanMatrix.A,hij,hn,hn.symm]
      · have hn' : ¬(i.val+1 = j.val ∨ j.val+1 = i.val) := fun h => hn h.symm
        simp [cartan,CartanMatrix.A,hij,hn,hn']
  rw [mulVec,dotProduct]
  simp_rw [he,sum_sub_distrib,Cauchy.neighbour_sum i f h₀ hd]
  simp [sub_sub]

theorem cartan_bridge (d : ℕ) : cartan d * bridge d = 1 := by
  ext i j
  let f := fun x : ℝ => min x (height j:ℝ) - x * height j / d
  have h₀ : f 0 = 0 := by simp [f]
  have hd' : (d:ℝ) ≠ 0 := ((height_bound j).1.trans (height_bound j).2).ne'
  have hd : f d = 0 := by
    unfold f
    rw [min_eq_right (height_bound j).2.le,mul_div_cancel_left₀ _ hd',sub_self]
  change (cartan d *ᵥ (fun k => f (height k))) i = _
  rw [cartan_difference i f h₀ hd,Matrix.one_apply]
  unfold f
  rcases lt_trichotomy i.val j.val with h | h | h
  · have hx : (height i:ℝ)+1 ≤ height j := by
      exact_mod_cast (show height i + 1 ≤ height j by unfold height; omega)
    rw [ite_eq_right (show i ≠ j from fun e => h.ne (congrArg Fin.val e)),min_eq_left (by linarith only [hx]),
      min_eq_left (by linarith only [hx]),min_eq_left hx]
    ring
  · have he := Fin.ext h
    subst j
    rw [ite_eq_left rfl,min_self,min_eq_left (by linarith),min_eq_right (by linarith)]
    ring
  · have hx : (height j:ℝ) ≤ (height i:ℝ)-1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast (show height j + 1 ≤ height i by unfold height; omega)
    rw [ite_eq_right (show i ≠ j from fun e => h.ne (congrArg Fin.val e.symm)),min_eq_right (by linarith only [hx]),min_eq_right hx,
      min_eq_right (by linarith only [hx])]
    ring

theorem bridge_cartan (d : ℕ) : bridge d * cartan d = 1 :=
  mul_eq_one_comm.mp (cartan_bridge d)

theorem cartan_inverse (d : ℕ) : (cartan d)⁻¹ = bridge d :=
  Matrix.inv_eq_right_inv (cartan_bridge d)

theorem cartan_vector (k i : Plane d) :
    (cartan d *ᵥ vector k) i =
      eigen k.val * (mode d k.val).eval ((height i:ℝ)-1) := by
  rw [show vector k = (fun j => sample d (mode d k.val) (height j)) from rfl,
    cartan_difference i _ (sample_zero _ _) (sample_last _ _),mode_step]

theorem vector_eigen (k : Plane d) :
    generator d *ᵥ vector k = eigen k.val • vector k := by
  ext i
  rw [generator,← mulVec_mulVec,mulVec_diagonal,cartan_vector,Pi.smul_apply,smul_eq_mul,
    vector,sample,weight]
  ring

theorem vector_nonzero (k : Plane d) : vector k ≠ 0 := by
  let i : Plane d := ⟨0,by have := k.isLt; omega⟩
  have hi : (height i:ℝ) = 1 := by simp [i,height]
  have hk : (k.val:ℝ)+1 < d := by exact_mod_cast height_lt k
  have hh : vector k i ≠ 0 := by
    change weight i * (mode d k.val).eval ((height i:ℝ)-1) ≠ 0
    rw [hi,sub_self]
    exact mul_ne_zero (weight_pos i).ne' (mode_first hk)
  exact fun h => hh (congrFun h i)

end Kpz.Profile.Toda
