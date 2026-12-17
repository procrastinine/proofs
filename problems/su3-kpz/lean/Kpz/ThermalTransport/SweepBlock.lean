import Kpz.ThermalTransport.SquarePad

/-!
# Sweeps on consecutive intervals

The product on any subinterval is the padded product on a free chain
of the same length. Splitting a sweep at the first site of the
observable separates its fixed local output from propagation across
the fresh interval on the left.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α] {d n m k o : ℕ} [NeZero d]
    (R : Gate α d)

omit [Fintype α] [DecidableEq α] in
theorem pad_nested_joint {r : ℕ} (h : o+m ≤ n) (h' : k+r ≤ m) (A : Joint α d r) :
    pad n o (pad m k A) = pad n (o+k) A := by
  refine ext_blocks fun a b => ?_
  rw [block_pad,block_pad,block_pad,pad_nested h h']

theorem pad_partial (h : o+m ≤ n) (hk : k ≤ m) :
    pad n o (R.Uk (r := m) k) = R.Pk o k := by
  induction k with
  | zero => rw [Gate.Uk,Gate.Pk,pad_one]
  | succ k ih =>
    rw [R.Uk_succ (by omega),pad_mul _ _ h,ih (by omega),Gate.Pk,dite_eq_left (by omega),
      pad_gate R h _ ⟨o+k,by omega⟩ rfl]

theorem pad_full (h : o+m ≤ n) :
    pad n o (R.Ug (r := m)) = R.Pk o m := by
  rw [← R.Uk_eq_Ug,pad_partial R h le_rfl]

variable [Nonempty α]

theorem pad_prefix (hm : m ≤ n) : pad n 0 (R.Ug (r := m)) = R.Uk m := by
  have e := R.Uk_add (r := n) 0 m
  rw [zero_add,Gate.Uk,Matrix.mul_one] at e
  rw [pad_full R (by omega),← e]

theorem pad_split (hm : m+k ≤ n) :
    R.Uk (r := n) (m+k) =
      pad n m (R.Ug (r := k)) * pad n 0 (R.Ug (r := m)) := by
  rw [pad_full R hm,pad_prefix R (by omega),R.Uk_add]

/-- Conjugation in a fixed ambient chain, after padding a local seed
on the sites immediately following the first k sites. -/
def extendLeft (n k : ℕ) : Joint α d m →ₗ[ℂ] Joint α d n where
  toFun A := (R.Uk k)ᴴ * pad n k A * R.Uk k
  map_add' _ _ := by rw [map_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

omit [Nonempty α] in
theorem extendLeft_eq (A : Joint α d m) :
    extendLeft R n k A = (R.Uk k)ᴴ * pad n k A * R.Uk k := rfl

theorem extendLeft_full (A : Joint α d m) (hk : k+m ≤ n) :
    extendLeft R n k ((R.Ug)ᴴ * A * R.Ug) =
      (R.Uk (k+m))ᴴ * pad n k A * R.Uk (k+m) := by
  rw [extendLeft_eq,pad_mul _ _ hk,pad_mul _ _ hk,pad_star,pad_full R hk,
    R.Uk_add,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Nonempty α] in
theorem extendLeft_pad (A : Joint α d m) (hk : k+m ≤ n) {l : ℕ} (ho : o+n ≤ l) :
    pad l o (extendLeft R n k A) =
      (R.Pk o k)ᴴ * pad l (o+k) A * R.Pk o k := by
  rw [extendLeft_eq,pad_mul _ _ ho,pad_mul _ _ ho,pad_star,
    pad_partial R ho (by omega),pad_nested_joint ho hk]

theorem extendLeft_step (A : Joint α d m) (hk : k+1+m ≤ n) :
    extendLeft R n (k+1) A =
      (R.Rg (⟨0,by omega⟩ : Fin n))ᴴ *
        pad n 1 (extendLeft R (k+m) k A) * R.Rg (⟨0,by omega⟩ : Fin n) := by
  rw [extendLeft_pad R _ le_rfl (by omega),extendLeft_eq,
    show k+1 = 1+k by omega,R.Uk_add,R.Uk_succ (show 0 < n by omega),
    Gate.Uk,Matrix.mul_one,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Sweep a register matrix through a fresh interval. -/
def registerSweep (Q : Matrix α α ℂ) (k : ℕ) : Joint α d k :=
  R.Ugᴴ * auxHom α _ Q * R.Ug

theorem extendLeft_product (A : Obs d m) (Q : Matrix α α ℂ) (hk : k+m ≤ n) :
    extendLeft R n k (siteHom α _ A * auxHom α _ Q) =
      siteHom α _ (padL d 0 n k m A) * pad n 0 (registerSweep R Q k) := by
  have hc := R.commute_Uk (r := n) (x := siteHom α _ (padL d 0 n k m A)) k
    (fun i hi => R.commute_siteHom_Rg (fun a b => pad_after A i hi a b))
  rw [extendLeft_eq,pad_mul _ _ hk,pad_site,pad_aux,registerSweep,
    pad_mul _ _ (by omega : 0+k ≤ n),pad_mul _ _ (by omega : 0+k ≤ n),
    pad_star,pad_prefix R (by omega),pad_aux,← Matrix.mul_assoc _ (siteHom _ _ _),← hc.2.eq]
  simp only [Matrix.mul_assoc]

end Kpz.ThermalTransport.Auxiliary
