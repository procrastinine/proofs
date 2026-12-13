module

public import Quench.Three.Contour.KernelDeriv
public import Quench.Three.Contour.Factors

/-!
# Pairing two holomorphic functions without a common zero

Summation over the two lists of factors gives the logarithmic
pairing. Changing local branches produces the endpoint product and
two sums of corrections evaluated at the roots.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

namespace Factors

variable {U : Set ℂ} {f g : ℂ → ℂ} (F : Factors U f) (G : Factors U g) {o z : ℂ}

def raw (o z : ℂ) (A : F.index → ℂ) (B : G.index → ℂ) :=
  ∑ i, ∑ j, Atom.kernel o (F.entry i) (G.entry j) z (A i) (B j)

def correction (D : F.index → ℂ) :=
  ∑ i, D i * G.logValue (F.entry i).anchor

theorem separate (h : ∀ z ∈ U, f z = 0 → g z ≠ 0) (i : F.index) (j : G.index) :
    (F.entry i).Separate (G.entry j) :=
  fun _ hz he => G.regular hz (h _ hz (F.vanishes hz he)) j

theorem correction_sum (D : F.index → ℂ) (E B : G.index → ℂ) :
    ∑ i, ∑ j, (D i * (B j - (G.entry j).principal (F.entry i).anchor) +
      E j * (F.entry i).principal (G.entry j).anchor) =
      (∑ i, D i) * (∑ j, B j) - F.correction G D + G.correction F E := by
  simp only [mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [sum_comm (f := fun i j => E j * (F.entry i).principal (G.entry j).anchor)]
  simp only [correction,logValue,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (f := fun i j => D i * B j)]

theorem raw_change {A A' : F.index → ℂ} {B B' : G.index → ℂ}
    (h : ∀ z ∈ U, f z = 0 → g z ≠ 0) (ha : ∀ i, (F.entry i).Valid z (A i))
    (hb : ∀ j, (G.entry j).Valid z (B j)) (ha' : ∀ i, (F.entry i).Valid z (A' i))
    (hb' : ∀ j, (G.entry j).Valid z (B' j)) :
    F.raw G o z A' B' = F.raw G o z A B +
      res (((∑ i, A' i) - ∑ i, A i) * (∑ j, B j) -
        F.correction G (A'-A) + G.correction F (B'-B)) := by
  have h₀ := F.correction_sum G (A'-A) (B'-B) B
  simp only [Pi.sub_apply,sum_sub_distrib] at h₀
  rw [← h₀]
  simp only [raw,map_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    Atom.kernel_change o (F.separate G h i j) (ha i) (hb j) (ha' i) (hb' j)

def principal (z : ℂ) (i : F.index) := (F.entry i).principal z
def branches (z w : ℂ) (i : F.index) := (F.entry i).branch z w

def pair (o z A B : ℂ) :=
  F.raw G o z (F.principal z) (G.principal z) + res ((A-F.logValue z) * B)

def localPair (o z w A B : ℂ) :=
  F.raw G o w (F.branches z w) (G.branches z w) + res ((A-F.logBranch z w) * B)

theorem pair_change (o z : ℂ) {A B A' B' : ℂ} (hz : z ∈ U)
    (ha : exp A = f z) (hb : exp B = g z) (hb' : exp B' = g z) :
    F.pair G o z A' B' = F.pair G o z A B + res ((A'-A)*B') := by
  have hf : f z ≠ 0 := ha ▸ exp_ne_zero _
  have hc : exp (A-F.logValue z) = 1 := by
    rw [exp_sub, ha, F.exp_logValue hz hf, div_self hf]
  rw [pair,pair,res_congr_right hc (hb.trans hb'.symm),add_assoc,← map_add]
  congr 2
  ring

theorem pair_germ (hU : Rectangular U) (hz : z ∈ U)
    (h : ∀ z ∈ U, f z = 0 → g z ≠ 0) {A B : ℂ → ℂ}
    (ha : BranchAt f A z) (hb : BranchAt g B z) :
    ∀ᶠ w in 𝓝 z, F.pair G o w (A w) (B w) = F.localPair G o z w (A w) (B w) +
      res (F.correction G (F.branches z w-F.principal w) -
        G.correction F (G.branches z w-G.principal w)) := by
  filter_upwards [hU.opens.mem_nhds hz,ha.lifts,hb.lifts,
    (F.logBranch_lifts hU.opens hz ha.ne).lifts,
    eventually_all.mpr (fun i => (F.entry i).branch_valid hz (F.regular hz ha.ne i)),
    eventually_all.mpr (fun j => (G.entry j).branch_valid hz (G.regular hz hb.ne j))]
    with w hw hw₁ hw₂ hw₃ hf hg
  have h₁ : f w ≠ 0 := hw₁ ▸ exp_ne_zero _
  have h₂ : g w ≠ 0 := hw₂ ▸ exp_ne_zero _
  have he := F.raw_change G (o := o) (z := w) (A := F.principal w) (B := G.principal w)
    (A' := F.branches z w) (B' := G.branches z w) h
    (fun i => (F.entry i).principal_valid (F.regular hw h₁ i))
    (fun i => (G.entry i).principal_valid (G.regular hw h₂ i)) hf hg
  have hc : exp (F.logBranch z w - F.logValue w) = 1 := by
    rw [exp_sub, hw₃, F.exp_logValue hw h₁, div_self h₁]
  rw [pair,localPair,he]
  change _ = _ + res ((F.logBranch z w-F.logValue w) * G.logValue w - _ + _) + _ + _
  rw [map_add,map_sub,res_congr_right hc ((G.exp_logValue hw h₂).trans hw₂.symm)]
  simp only [← add_assoc, map_sub]
  rw [show A w-F.logValue w = A w-F.logBranch z w + (F.logBranch z w-F.logValue w) by ring,
    add_mul,map_add]
  abel

end Factors

end Quench.Potts.Contour
end
