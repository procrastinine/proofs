import Kpz.Yangian.Tracial

/-!
# Exact support in the open chain

Placing an operator on a bond preserves the normalized trace. A
partial trace over either endpoint turns it into the corresponding
one-site operator at the other endpoint. This identifies the parts
of a sum on distinct exact supports which are orthogonal.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {d n m o : ℕ} [NeZero d]

def place (j : Fin n) : Two d →ₗ[ℂ] ChainOp d (n+1) :=
  (padL d 0 (n+1) j.val 2).comp (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).toLinearMap

lemma place_apply (j : Fin n) (X : Two d) :
    place j X = padL d 0 (n+1) j.val 2 (toCfg X) := rfl

lemma place_mul (j : Fin n) (X Y : Two d) :
    place j (X * Y) = place j X * place j Y := pad_bond j _ _

lemma place_one (j : Fin n) : place (d := d) j 1 = 1 := by
  rw [← one_kronecker_one (m := Fin d) (n := Fin d), place_apply, pad_left, loc_one]

lemma place_ad (j : Fin n) (X Y : Two d) :
    place j (adM X Y) = adM (place j X) (place j Y) := ad_pad j _ _

lemma place_star (j : Fin n) (X : Two d) : (place j X)ᴴ = place j Xᴴ := by
  rw [place_apply, place_apply, ← toCfg_conjTranspose, padL_conjTranspose (by omega)]

lemma ntr_place (j : Fin n) (X : Two d) : ntr (place j X) = ntr X :=
  ntr_embedding _ (place_one j) (place_mul j) X

lemma ms_place (j : Fin n) (X : Two d) : ms (place j X) = ms X := by
  rw [ms, place_star, ← place_mul, ntr_place, ms]

lemma place_kron (j : Fin n) (A B : One d) :
    place j (A ⊗ₖ B) = loc j.castSucc A * loc j.succ B := pad_kron j A B

lemma place_left (j : Fin n) (A : One d) :
    place j (A ⊗ₖ (1 : One d)) = loc j.castSucc A := pad_left j A

lemma place_right (j : Fin n) (A : One d) :
    place j ((1 : One d) ⊗ₖ A) = loc j.succ A := pad_right j A

lemma place_total (j : Fin n) (A : One d) :
    place j (total A) = loc j.castSucc A + loc j.succ A := by
  rw [total_apply, map_add, place_left, place_right]

lemma place_away {j : Fin n} {x : Fin (n+1)} (h₀ : x ≠ j.castSucc)
    (h₁ : x ≠ j.succ) (X : Two d) : (siteMU x).Comm (place j X) :=
  comm_padL (by omega) 0 (toCfg X) _ (fun e => h₀ (Fin.ext e)) (fun e => h₁ (Fin.ext e))

omit [NeZero d] in
lemma sum_two (X : Two d) :
    X = ∑ i, ∑ j, ∑ a, ∑ b, X (i,a) (j,b) •
      (Matrix.single i j 1 ⊗ₖ Matrix.single a b (1 : ℂ)) := by
  simpa only [auxHom_apply, siteHom_apply, ← mul_kronecker_mul, mul_one, one_mul] using
    Kpz.Rows.Finite.kron_decomp X

omit [NeZero d] in
lemma trL_sum {ι : Type*} (s : Finset ι) (f : ι → Two d) :
    trL (∑ i ∈ s, f i) = ∑ i ∈ s, trL (f i) := map_sum trLL _ _

lemma place_ptr_left (j : Fin n) (X : Two d) :
    (siteMU j.castSucc).ptr (place j X) = loc j.succ (trL X) := by
  have he : j.castSucc ≠ j.succ := by intro h; simpa using congrArg Fin.val h
  rw [sum_two X]
  simp only [map_sum, MU.ptr_sum, trL_sum, loc_sum, map_smul, place_kron,
    MU.ptr_smul, ptr_loc_loc_left he, trL_smul, trL_kron, loc_smul, ntr, Fintype.card_fin]

lemma place_ptr_right (j : Fin n) (X : Two d) :
    (siteMU j.succ).ptr (place j X) = loc j.castSucc (trR X) := by
  have he : j.castSucc ≠ j.succ := by intro h; simpa using congrArg Fin.val h
  rw [sum_two X]
  simp only [map_sum, MU.ptr_sum, trR_sum, loc_sum, map_smul, place_kron,
    MU.ptr_smul, ptr_loc_loc_right he, trR_smul, trR_kron, loc_smul, ntr, Fintype.card_fin]

lemma pad_place (ho : o + (m+1) ≤ n+1) (j : Fin m) (k : Fin n)
    (hk : k.val = o + j.val) (X : Two d) :
    padL d 0 (n+1) o (m+1) (place j X) = place k X := by
  rw [sum_two X]
  simp only [map_sum, map_smul, place_kron, padL_mul ho,
    padL_loc ho 0 j.castSucc k.castSucc (by simpa using hk),
    padL_loc ho 0 j.succ k.succ (by simp [hk,Nat.add_assoc])]

lemma ntr_ptr {X : ChainOp d n} (j : Fin n) : ntr ((siteMU j).ptr X) = ntr X := by
  rw [ntr, ntr, MU.trace_ptr]

lemma ntr_orth {j : Fin n} {X Y : ChainOp d n} (hx : (siteMU j).ptr X = 0)
    (hy : (siteMU j).Comm Y) : ntr (Xᴴ * Y) = 0 := by
  rw [← ntr_ptr j, MU.ptr_mul_right _ hy, ← MU.ptr_conjTranspose _ (siteMU_star j),
    hx, conjTranspose_zero, zero_mul, ntr_zero]

lemma loc_orth {x y : Fin n} (hxy : x ≠ y) {A : One d} (hA : ntr A = 0) (B : One d) :
    ntr ((loc x A)ᴴ * loc y B) = 0 := by
  refine ntr_orth (j := x) ?_ (comm_loc_of_ne hxy.symm _)
  rw [ntr, Fintype.card_fin] at hA
  rw [ptr_loc_self, hA, zero_smul]

end Kpz.Yangian
