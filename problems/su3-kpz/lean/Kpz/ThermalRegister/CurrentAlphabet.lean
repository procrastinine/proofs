import Kpz.ThermalRegister.CurrentSymbols

/-!
# Bounds on physical entries

A product of two local operators has a single intermediate physical
index. This gives closure of the entrywise commutator bounds at a cost
depending only on the physical dimension.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}

variable {Z W : PairM α (Fin d)}

def Entries (L : ι → Mat α) (ε : ℝ) (Z : PairM α (Fin d)) (a : ℝ) :=
  ∀ i j, Symbol L ε (entry i j Z) a

lemma Entries.add (hx : Entries L ε Z a) (hy : Entries L ε W b) :
    Entries L ε (Z+W) (a+b) := by
  intro i j
  rw [map_add]
  exact (hx i j).add (hy i j)

lemma Entries.sub (hx : Entries L ε Z a) (hy : Entries L ε W b) :
    Entries L ε (Z-W) (a+b) := by
  intro i j
  rw [map_sub]
  exact (hx i j).sub (hy i j)

lemma Entries.smul (hx : Entries L ε Z a) (z : ℂ) :
    Entries L ε (z • Z) (‖z‖ * a) := by
  intro i j
  rw [map_smul]
  exact (hx i j).smul z

lemma Entries.mono (hx : Entries L ε Z a) (he : 0 ≤ ε) (h : a ≤ b) :
    Entries L ε Z b := fun i j => (hx i j).mono he h

lemma Entries.scale (hx : Entries L ε Z a) (he : 0 ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ b)
    (ha : 0 ≤ a) : Entries L ε (z • Z) (b * a) :=
  (hx.smul z).mono he (mul_le_mul_of_nonneg_right hz ha)

omit [Fintype α] [DecidableEq α] in
lemma entry_kron (i j : Fin d) (X : Mat α) (Y : One d) :
    entry i j (X ⊗ₖ Y) = Y i j • X := by
  ext a b
  rw [entry_apply,kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

omit [DecidableEq α] in
lemma entry_mul (i j : Fin d) (Z W : PairM α (Fin d)) :
    entry i j (Z*W) = ∑ k, entry i k Z * entry k j W := by
  ext a b
  simp only [entry_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype α] in
lemma entry_one (i j : Fin d) :
    entry i j (1 : PairM α (Fin d)) = (1 : One d) i j • (1 : Mat α) := by
  ext a b
  simp [entry_apply,Matrix.one_apply,ite_and]

omit [Fintype α] [DecidableEq α] in
lemma entry_star (i j : Fin d) (Z : PairM α (Fin d)) :
    entry i j Zᴴ = (entry j i Z)ᴴ := rfl

variable [Nonempty α]

lemma Entries.one (he : 0 ≤ ε) : Entries L ε (1 : PairM α (Fin d)) 1 := by
  intro i j
  rw [entry_one]
  exact ((Symbol.one he).smul _).mono he (by by_cases h : i=j <;> simp [Matrix.one_apply,h])

lemma Entries.mul (hx : Entries L ε Z a) (hy : Entries L ε W b) (he : 0 ≤ ε) :
    Entries L ε (Z*W) (d * (4*a*b)) := by
  intro i j
  rw [entry_mul]
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    Symbol.sum he univ (fun k _ => (hx i k).mul (hy k j) he)

lemma Entries.sum {κ : Type} (S : Finset κ)
    {Z : κ → PairM α (Fin d)} {a : κ → ℝ} (he : 0 ≤ ε)
    (h : ∀ j ∈ S, Entries L ε (Z j) (a j)) :
    Entries L ε (∑ j ∈ S, Z j) (∑ j ∈ S, a j) := by
  intro i j
  rw [map_sum]
  exact Symbol.sum he _ (fun k hk => h k hk i j)

omit [Nonempty α] in
lemma Smooth.adjoint (hL : ∀ i, (L i)ᴴ = L i) (hx : Smooth L ε X a) :
    Smooth L ε Xᴴ a := by
  have he (i : ι) (Z : Mat α) : adM (L i) Zᴴ = -(adM (L i) Z)ᴴ := by
    rw [ad_apply,ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hL,neg_sub]
  refine Smooth.of_bounds (by rw [l2_opNorm_conjTranspose]; exact hx.norm)
    (fun i => by rw [he,norm_neg,l2_opNorm_conjTranspose]; exact hx.first i) ?_
  intro i j
  rw [he,map_neg,he,neg_neg,l2_opNorm_conjTranspose,sq,mul_assoc]
  exact (hx.next j).first i

end Kpz.ThermalRegister.Response

