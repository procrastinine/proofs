import Kpz.ThermalCorrected.CellLists
import Kpz.ThermalCorrected.ClusterSegment
import Kpz.ThermalTransport.ProductBlocks

/-!
# Densities of consecutive intervals in one chain

All densities are matrices of the same finite chain. The free density of
an interval is a sum over lists of blocks, and a density ending at a
selected cut uses only the lists with a long last block. Exposing the
first cell of a free interval, or the last cell before a selected cut,
gives exact matrix identities. What remains after summing over cells up
to a prescribed length has exponentially small trace.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {d n m a b c k : ℕ} [NeZero d]

/-- A positive matrix on the sites from a up to b, with its trace. -/
structure Weighted (a b : ℕ) (w : ℝ) (P : Obs d n) : Prop where
  nonneg : 0 ≤ P
  mass : ntr P = w
  left : After a P
  right : Before b P

namespace Weighted

variable {P Q : Obs d n} {v w x : ℝ}

lemma zero : Weighted a b 0 (0 : Obs d n) :=
  ⟨le_rfl,by simp [ntr],Avoid.zero,Avoid.zero⟩

lemma one : Weighted a b 1 (1 : Obs d n) :=
  ⟨zero_le_one,by rw [ntr_one,Complex.ofReal_one],Avoid.one,Avoid.one⟩

lemma add (hp : Weighted a b v P) (hq : Weighted a b w Q) : Weighted a b (v+w) (P+Q) :=
  ⟨add_nonneg hp.nonneg hq.nonneg,by rw [ntr_add,hp.mass,hq.mass,Complex.ofReal_add],
    hp.left.add hq.left,hp.right.add hq.right⟩

lemma smul (hx : 0 ≤ x) (hp : Weighted a b w P) : Weighted a b (x*w) (x • P) :=
  ⟨smul_nonneg hx hp.nonneg,by
    rw [← Complex.coe_smul,ntr_smul,hp.mass,Complex.ofReal_mul],
    hp.left.real x,hp.right.real x⟩

lemma sum {I : Type*} {s : Finset I} {f : I → Obs d n} {w : I → ℝ}
    (h : ∀ i ∈ s, Weighted a b (w i) (f i)) :
    Weighted a b (∑ i ∈ s, w i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma mul (hp : Weighted a b v P) (hq : Weighted b c w Q) (ha : a ≤ b) (hb : b ≤ c) :
    Weighted a c (v*w) (P*Q) :=
  ⟨(commute_separate hp.right hq.left).mul_nonneg hp.nonneg hq.nonneg,by
    rw [ntr_separate hp.right hq.left,hp.mass,hq.mass,Complex.ofReal_mul],
    hp.left.mul (hq.left.weaken ha),(hp.right.weaken hb).mul hq.right⟩

lemma widen (hp : Weighted a b w P) {a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    Weighted a' b' w P :=
  ⟨hp.nonneg,hp.mass,hp.left.weaken ha,hp.right.weaken hb⟩

lemma nonneg_mass (hp : Weighted a b w P) : 0 ≤ w := by
  have h := nonneg_ntr_product hp.nonneg (zero_le_one' (Obs d n))
  rw [Matrix.mul_one,hp.mass] at h
  exact Complex.zero_le_real.mp h

lemma estimate (hp : Weighted a b w P) (X : Obs d n) : ‖ntr (P*X)‖ ≤ w*‖X‖ := by
  by_cases hw : w = 0
  · have he : P = 0 := by
      have h := nonneg_iff_posSemidef.mp hp.nonneg
      refine h.trace_eq_zero_iff.mp ?_
      have hm := hp.mass
      rw [hw,Complex.ofReal_zero,ntr,mul_eq_zero] at hm
      exact hm.resolve_left (inv_ne_zero (by exact_mod_cast Fintype.card_ne_zero))
    rw [he,Matrix.zero_mul,hw,zero_mul,ntr,Matrix.trace_zero,mul_zero,norm_zero]
  · have h₀ : 0 < w := lt_of_le_of_ne hp.nonneg_mass (Ne.symm hw)
    have h := (hp.smul (inv_nonneg.mpr h₀.le))
    have ht := state_estimate h.nonneg (by rw [h.mass,inv_mul_cancel₀ hw,Complex.ofReal_one]) X
    rw [Matrix.smul_mul,← Complex.coe_smul,ntr_smul,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr h₀.le),inv_mul_le_iff₀ h₀] at ht
    exact ht

end Weighted

variable (η : Bond d) (β : ℝ) (T : Scale (Z η β))

/-- A list of blocks beginning at site a. -/
def run (n a : ℕ) (js : List ℕ) : Obs d n := padL d 0 n a _ (chain η β js).mat

lemma chain_append (js ks : List ℕ) :
    chain η β (js ++ ks) = (chain η β js).join (chain η β ks) := by
  induction js with
  | nil => exact (Segment.empty_join _).symm
  | cons j js ih =>
    change (interval η β j).join (chain η β (js ++ ks)) =
      ((interval η β j).join (chain η β js)).join (chain η β ks)
    rw [ih,Segment.join_assoc]

lemma run_append {js ks : List ℕ} (h : a + span (js ++ ks) 0 ≤ n) :
    run η β n a (js ++ ks) = run η β n a js * run η β n (a + span js 0) ks := by
  have he : a + ((chain η β js).len + (chain η β ks).len) ≤ n := by
    rw [chain_length,chain_length,← span_eq js (span ks 0),← span_append]
    exact h
  rw [run,chain_append]
  change padL d 0 n a _ (tensor (chain η β js).mat (chain η β ks).mat) = _
  rw [Kpz.ThermalTransport.Difference.pad_tensor _ _ he,run,run,← chain_length η β js]

lemma run_nil (h : a ≤ n) : run η β n a [] = 1 :=
  pad_identity (r:=0) (show a + 0 ≤ n from h) 0

lemma run_weighted {js : List ℕ} (h : a + span js 0 ≤ n) :
    Weighted a (a + span js 0) 1 (run η β n a js) := by
  have hl : a + (chain η β js).len ≤ n := by rw [chain_length]; exact h
  refine ⟨pad_nonnegative hl (chain η β js).nonneg,?_,pad_after _,?_⟩
  · rw [run,ntr_pad hl,(chain η β js).normalized,Complex.ofReal_one]
  · rw [← chain_length η β js]
    exact pad_before _

/-- The free density of k sites beginning at a. Its trace is the
renewal probability of the whole interval. -/
def free (n a k : ℕ) : Obs d n :=
  ∑ js ∈ pieces k, (law η β T).product js • run η β n a js

/-- The part of the free density in which the endpoint is a selected cut. -/
def selected (m n a k : ℕ) : Obs d n :=
  ∑ js ∈ Cell.cuts m k, (law η β T).product js • run η β n a js

/-- The state of one cell beginning at a. -/
def cellAt (n a : ℕ) (x : Cell m) : Obs d n := run η β n a (Cell.blocks x)

lemma cellAt_weighted {x : Cell m} (h : a + Cell.size x ≤ n) :
    Weighted a (a + Cell.size x) 1 (cellAt η β n a x) := run_weighted η β h

lemma free_weighted (h : a + k ≤ n) :
    Weighted a (a+k) ((law η β T).u k) (free η β T n a k) := by
  rw [← (law η β T).product_mass k]
  refine Weighted.sum fun js hj => ?_
  have he := (mem_pieces _ _).mp hj
  have hw := (run_weighted η β (n:=n) (a:=a) (js:=js) (by omega)).smul
    ((law η β T).product_pos js).le
  rwa [he,mul_one] at hw

lemma cutMass_sum (L : Law) (m k : ℕ) :
    ∑ js ∈ Cell.cuts m k, L.product js = Cell.cutMass L m k := by
  classical
  rw [Cell.cuts,sum_filter,Cell.cutMass]

lemma selected_weighted (h : a + k ≤ n) :
    Weighted a (a+k) (Cell.cutMass (law η β T) m k) (selected η β T m n a k) := by
  rw [← cutMass_sum]
  refine Weighted.sum fun js hj => ?_
  have he := (Cell.mem_cuts.mp hj).1
  have hw := (run_weighted η β (n:=n) (a:=a) (js:=js) (by omega)).smul
    ((law η β T).product_pos js).le
  rwa [he,mul_one] at hw

lemma selected_zero (h : a ≤ n) : selected η β T m n a 0 = 1 := by
  rw [selected,Cell.cuts_zero,sum_singleton,Law.product_nil,one_smul,run_nil η β h]

lemma product_append (L : Law) (js ks : List ℕ) :
    L.product (js ++ ks) = L.product js * L.product ks := by
  simp [Law.product]

/-- Exposing the first cell of a free interval. -/
theorem free_first (m : ℕ) (h : a + k ≤ n) :
    free η β T n a k =
      ∑ x ∈ Cell.upTo m k, Cell.prob (law η β T) x •
        (cellAt η β n a x * free η β T n (a+Cell.size x) (k-Cell.size x)) +
      ∑ js ∈ Cell.shorts m k, (law η β T).product js • run η β n a js := by
  rw [free,Cell.first_sum m k]
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [free,Finset.mul_sum,Finset.smul_sum]
  refine sum_congr rfl fun ks hk => ?_
  have h₁ := Cell.mem_upTo.mp hx
  have h₂ := (mem_pieces _ _).mp hk
  rw [product_append,run_append η β (by rw [Cell.span_blocks_append,h₂]; omega),
    Matrix.mul_smul,smul_smul]
  rfl

/-- Exposing the last cell before a selected cut. -/
theorem selected_last (hk : 0 < k) (h : a + k ≤ n) :
    selected η β T m n a k =
      ∑ x ∈ Cell.upTo m k, Cell.prob (law η β T) x •
        (selected η β T m n a (k-Cell.size x) *
          cellAt η β n (a+(k-Cell.size x)) x) := by
  rw [selected,Cell.last_sum m hk]
  refine sum_congr rfl fun x hx => ?_
  rw [selected,Finset.sum_mul,Finset.smul_sum]
  refine sum_congr rfl fun ks hk' => ?_
  have h₁ := Cell.mem_upTo.mp hx
  have h₂ := (Cell.mem_cuts.mp hk').1
  rw [product_append,run_append η β (by
      rw [span_append,span_eq,h₂]
      change a + (k - Cell.size x + Cell.size x) ≤ n
      omega),h₂,Matrix.smul_mul,smul_smul,mul_comm]
  rfl

end Kpz.ThermalTransport.FiniteRow.Renewal
