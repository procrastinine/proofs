module

public import Quench.Thermal.Towers.Signed
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Summation against a positive symmetric matrix

The index set is countable but its mass can be infinite. The
identities below keep track of the absolute convergence needed when
the two coordinates are summed in a different order.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

structure Positive (ν : Matrix) : Prop where
  nonneg : ∀ i j, 0 ≤ ν i j
  symm : ∀ i j, ν i j = ν j i

def term (ν F : Matrix) (p : ℕ × ℕ) := ν p.1 p.2 * F p.1 p.2
def FiniteTest (ν F : Matrix) := Summable (term ν F)
def total (ν F : Matrix) := ∑' p, term ν F p

def tensor (f g : ℕ → ℝ) (i j : ℕ) := f i * g j
def pair (ν : Matrix) (f g : ℕ → ℝ) := total ν (tensor f g)
def Moment (ν : Matrix) (f : ℕ → ℝ) := FiniteTest ν (tensor f f)

def transpose (F : Matrix) (i j : ℕ) := F j i

variable {ν F H : Matrix} {f g w : ℕ → ℝ} {C D : ℝ}

theorem FiniteTest.summable (h : FiniteTest ν F) : Summable (term ν F) := h

theorem FiniteTest.congr (h : FiniteTest ν F) (hf : ∀ i j, F i j = H i j) : FiniteTest ν H :=
  h.summable.congr fun p => by rw [term,term,hf]

theorem total_congr (ν : Matrix) (hf : ∀ i j, F i j = H i j) :
    total ν F = total ν H := tsum_congr fun p => by rw [term,term,hf]

theorem FiniteTest.add (h : FiniteTest ν F) (k : FiniteTest ν H) :
    FiniteTest ν (fun i j => F i j + H i j) :=
  (h.summable.add k.summable).congr fun _ => (mul_add _ _ _).symm

theorem FiniteTest.sub (h : FiniteTest ν F) (k : FiniteTest ν H) :
    FiniteTest ν (fun i j => F i j - H i j) :=
  (h.summable.sub k.summable).congr fun _ => (mul_sub _ _ _).symm

theorem FiniteTest.const_mul (h : FiniteTest ν F) (C : ℝ) :
    FiniteTest ν (fun i j => C * F i j) :=
  (h.summable.mul_left C).congr fun _ => mul_left_comm _ _ _

theorem FiniteTest.total_add (h : FiniteTest ν F) (k : FiniteTest ν H) :
    total ν (fun i j => F i j + H i j) = total ν F + total ν H := by
  rw [total,total,total,← h.summable.tsum_add k.summable]
  exact tsum_congr fun _ => mul_add _ _ _

theorem FiniteTest.total_sub (h : FiniteTest ν F) (k : FiniteTest ν H) :
    total ν (fun i j => F i j - H i j) = total ν F - total ν H := by
  rw [total,total,total,← h.summable.tsum_sub k.summable]
  exact tsum_congr fun _ => mul_sub _ _ _

theorem total_const_mul (ν F : Matrix) (C : ℝ) :
    total ν (fun i j => C * F i j) = C * total ν F := by
  rw [total,total,← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

theorem Positive.total_nonneg (hν : Positive ν) (hf : ∀ i j, 0 ≤ F i j) :
    0 ≤ total ν F :=
  tsum_nonneg fun _ => mul_nonneg (hν.nonneg _ _) (hf _ _)

theorem Positive.total_le (hν : Positive ν) (h : FiniteTest ν F) (k : FiniteTest ν H)
    (hh : ∀ i j, F i j ≤ H i j) : total ν F ≤ total ν H :=
  h.summable.tsum_le_tsum (fun _ => mul_le_mul_of_nonneg_left (hh _ _) (hν.nonneg _ _)) k

theorem Positive.bound (hν : Positive ν) (h : FiniteTest ν F) (hh : ∀ i j, |H i j| ≤ F i j) :
    FiniteTest ν H := by
  refine h.summable.of_norm_bounded fun p => ?_
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hν.nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hh _ _) (hν.nonneg _ _)

theorem Positive.mono (hν : Positive ν) (h : FiniteTest ν F)
    (hp : ∀ i j, 0 ≤ H i j) (hh : ∀ i j, H i j ≤ F i j) : FiniteTest ν H :=
  hν.bound h fun i j => by rw [abs_of_nonneg (hp i j)]; exact hh i j

theorem Positive.transpose_sum (hν : Positive ν) (h : FiniteTest ν F) :
    FiniteTest ν (transpose F) := by
  refine ((Equiv.prodComm ℕ ℕ).summable_iff.mpr h.summable).congr ?_
  intro p
  change ν p.2 p.1 * F p.2 p.1 = ν p.1 p.2 * F p.2 p.1
  rw [hν.symm]

theorem Positive.transpose_total (hν : Positive ν) (F : Matrix) :
    total ν (transpose F) = total ν F := by
  rw [total,total,← (Equiv.prodComm ℕ ℕ).tsum_eq (term ν F)]
  refine tsum_congr fun p => ?_
  change ν p.1 p.2 * F p.2 p.1 = ν p.2 p.1 * F p.2 p.1
  rw [hν.symm]

theorem Positive.pair_symm (hν : Positive ν) (f g : ℕ → ℝ) : pair ν f g = pair ν g f := by
  rw [pair,pair,← hν.transpose_total (tensor f g)]
  exact total_congr _ fun _ _ => mul_comm _ _

theorem Moment.finite (h : Moment ν f) : FiniteTest ν (tensor f f) := h

theorem Positive.product (hν : Positive ν) (hw : Moment ν w)
    (hf : ∀ i, |f i| ≤ C * w i) (hg : ∀ i, |g i| ≤ D * w i) :
    FiniteTest ν (tensor f g) := by
  refine hν.bound (hw.finite.const_mul (C*D)) fun i j => ?_
  rw [tensor,tensor,abs_mul,mul_mul_mul_comm C D]
  exact mul_le_mul (hf i) (hg j) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

theorem Positive.fatou (hν : Positive ν) {f : ℕ → Matrix}
    (hp : ∀ n i j, 0 ≤ f n i j) (hs : ∀ n, FiniteTest ν (f n))
    (hb : ∀ n, total ν (f n) ≤ C) (hl : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (F i j))) :
    FiniteTest ν F := by
  refine summable_of_sum_le (c := C) (fun p => mul_nonneg (hν.nonneg _ _)
    (ge_of_tendsto (hl _ _) (.of_forall fun n => hp n _ _))) fun s => ?_
  have ht : Tendsto (fun n => ∑ p ∈ s, term ν (f n) p) atTop
      (𝓝 (∑ p ∈ s, term ν F p)) :=
    tendsto_finsetSum _ fun p _ => (hl _ _).const_mul _
  exact le_of_tendsto ht (.of_forall fun n => ((hs n).summable.sum_le_tsum _
    fun _ _ => mul_nonneg (hν.nonneg _ _) (hp n _ _)).trans (hb n))

theorem Positive.dominated (hν : Positive ν) {f : ℕ → Matrix} (h : FiniteTest ν H)
    (hb : ∀ n i j, |f n i j| ≤ H i j)
    (hl : ∀ i j, Tendsto (fun n => f n i j) atTop (𝓝 (F i j))) :
    Tendsto (fun n => total ν (f n)) atTop (𝓝 (total ν F)) := by
  refine tendsto_tsum_of_dominated_convergence h.summable (fun _ => (hl _ _).const_mul _)
    (.of_forall fun n p => ?_)
  rw [term,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hν.nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (hb n _ _) (hν.nonneg _ _)

end Quench.Tower
end
