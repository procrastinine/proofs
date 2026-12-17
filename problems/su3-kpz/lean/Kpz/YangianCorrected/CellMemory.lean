import Kpz.YangianCorrected.CellJoin

/-!
# Deleting joins by shortening the step windows

A join retained at a cell boundary uses the usual memory of the sweep. At
a deleted join the window starts afresh in the new cell. Since each cell
spans a full memory length, the memory at a site depends on at most one
boundary decision.
-/

noncomputable section

namespace Kpz.Yangian.Corrected.CellWord

open Window
variable {A : Type*} [NormedRing A] [StarRing A] {d l k n : ℕ}


def memory (d k : ℕ) : (t : List ℕ) → (Fin t.length → Bool) → ℕ → ℕ
  | [], _, _ => d
  | n::t, b, j =>
    if j < k+n then (if j < k ∨ b 0 then d else min d (j-k))
    else memory d (k+n) t (fun i => b i.succ) j

lemma memory_le (d k : ℕ) (t : List ℕ) (b : Fin t.length → Bool) (j : ℕ) :
    memory d k t b j ≤ d := by
  induction t generalizing k with
  | nil => exact le_rfl
  | cons n t ih =>
    rw [memory]
    split
    · split <;> omega
    · exact ih _ _

lemma memory_before (d : ℕ) (t : List ℕ) (b : Fin t.length → Bool) {j : ℕ} (hj : j < k) :
    memory d k t b j = d := by
  cases t with
  | nil => rfl
  | cons n t => simp [memory,hj,show j < k+n by omega]

def path (U : Steps A) (d k : ℕ) : (t : List ℕ) → (Fin t.length → Bool) → unitary A
  | [], _ => 1
  | n::t, b =>
    let W := truncate U d
    ((if b 0 then edge W d k else 1) * (row W k (k+n))⁻¹) *
      path U d (k+n) t (fun i => b i.succ)

def masked (U : Steps A) (o : ℕ → ℕ) (l j : ℕ) := truncate U (o j) l j

lemma cell_path (U : Steps A) (hl : l+d ≤ k) (hn : d ≤ n)
    (t : List ℕ) (b : Fin (n::t).length → Bool) :
    (product (masked U (memory d k (n::t) b) l) k (k+n))⁻¹ =
      (if b 0 then edge (truncate U d) d k else 1) *
      (row (truncate U d) k (k+n))⁻¹ := by
  split
  next h =>
    have h' : product (masked U (memory d k (n::t) b) l) k (k+n) =
        product (truncate U d l) k (k+n) := by
      apply product_congr
      intro i hi hj
      simp [masked,memory,hj,h]
    rw [h']
    have he := local_step (local_truncate U d) hl hn
    rw [row,product_split _ (show l ≤ k by omega) (show k ≤ k+n by omega),
      mul_inv_rev,← row,mul_right_inj] at he
    exact he
  next h =>
    rw [one_mul]
    congr 1
    apply product_congr
    intro i hi hj
    simp only [masked,memory,ite_eq_left hj,ite_eq_right (not_or.mpr ⟨not_lt.mpr hi,h⟩),truncate]
    congr 1
    omega

theorem path_eq (U : Steps A) (hl : l+d ≤ k) {t : List ℕ} (ht : ∀ n ∈ t, d ≤ n)
    (b : Fin t.length → Bool) :
    (product (masked U (memory d k t b) l) k (k+t.sum))⁻¹ = path U d k t b := by
  induction t generalizing k with
  | nil => simp [product_empty _ le_rfl,path]
  | cons n t ih =>
    rw [List.sum_cons,← add_assoc,product_split _ (by omega : k ≤ k+n)
      (by omega : k+n ≤ k+n+t.sum),mul_inv_rev,cell_path U hl (ht _ (by simp)),path]
    congr 1
    rw [← ih (by omega : l+d ≤ k+n) (fun j hj => ht j (by simp [hj]))]
    congr 1
    apply product_congr
    intro i hi _
    simp [masked,memory,not_lt.mpr hi]

theorem masked_eq (U : Steps A) (hl : l+d ≤ k) {t : List ℕ} (ht : ∀ n ∈ t, d ≤ n)
    (b : Fin t.length → Bool) :
    (product (masked U (memory d k t b) l) l (k+t.sum))⁻¹ =
      (row (truncate U d) l k)⁻¹ * path U d k t b := by
  rw [product_split _ (show l ≤ k by omega) (show k ≤ k+t.sum by omega),
    mul_inv_rev,path_eq U hl ht]
  congr 2
  apply product_congr
  intro i _ hi
  rw [masked,memory_before d t b hi]

def coefficient : (n : ℕ) → (Fin n → Bool) → ℤ
  | 0, _ => 1
  | n+1, b => (if b 0 then 1 else -1) * coefficient n (fun i => b i.succ)

lemma coefficient_abs (n : ℕ) (b : Fin n → Bool) : |coefficient n b| = 1 := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    rw [coefficient,abs_mul,ih]
    split <;> simp

lemma coefficient_sum (n : ℕ) : ∑ b, coefficient n b = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [coefficient]
  | succ n =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (coefficient (n+1)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    simp [coefficient]

variable {B : Type*} [AddCommGroup B] (ρ : unitary A →* AddMonoid.End B)

theorem signed_paths (U : Steps A) (d k : ℕ) (t : List ℕ) :
    linked ρ (cells (truncate U d) d k t) =
      ∑ b, coefficient t.length b • ρ (path U d k t b) := by
  induction t generalizing k with
  | nil => simp [linked,cells,coefficient,path]
  | cons n t ih =>
    rw [show linked ρ (cells (truncate U d) d k (n::t)) =
      (ρ (edge (truncate U d) d k)-1) * ρ (row (truncate U d) k (k+n))⁻¹ *
        linked ρ (cells (truncate U d) d (k+n) t) by simp [linked,cells],ih]
    erw [← (Fin.consEquiv (fun _ : Fin (t.length+1) => Bool)).sum_comp
      (fun b => coefficient (n::t).length b • ρ (path U d k (n::t) b)),
      Fintype.sum_prod_type,Fintype.sum_bool]
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [List.length_cons,coefficient,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,
      ↓reduceIte,Bool.false_eq_true,one_mul,neg_one_mul,path,map_mul,neg_smul,
      mul_smul_comm,← sub_eq_add_neg,sub_mul]
    exact smul_sub _ _ _

theorem linked_memory (U : Steps A) (hl : l+d ≤ k) {t : List ℕ} (ht : ∀ n ∈ t, d ≤ n) :
    ρ (row (truncate U d) l k)⁻¹ * linked ρ (cells (truncate U d) d k t) =
      ∑ b, coefficient t.length b •
        ρ (product (masked U (memory d k t b) l) l (k+t.sum))⁻¹ := by
  simp only [signed_paths,Finset.mul_sum,masked_eq U hl ht,map_mul,mul_smul_comm]

end Kpz.Yangian.Corrected.CellWord

