import Kpz.YangianBoundary.Row
import Kpz.ThermalTransport.ThermalSlide

/-!
# Exchanging adjacent spectral parameters

The Yang–Baxter relation interchanges two neighboring letters by
a unitary on just those sites. It is independent of the spectral
variable and preserves the applied field, so the log partition
function is unchanged for every linear combination of charges.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)
    {p : Fin L}

section Spectral

lemma triple_13 {x y z : Fin L} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (M : Two d) :
    triple hxy hxz hyz (emb13 M) = pair hxz M := by
  rw [sum_two M, ← emb13Hom_apply]
  simp only [map_sum, map_smul, emb13Hom_apply, emb_right_kron, triple_kron, pair_kron,
    loc_one, one_mul]

def step {a b : Letter p} (h : a.site ≠ b.site) : ChainOp d L :=
  pair h (Q.R (a.shift - b.shift))

lemma step_unitary [NeZero d] {a b : Letter p} (h : a.site ≠ b.site) :
    (step Q h)ᴴ * step Q h = 1 ∧ step Q h * (step Q h)ᴴ = 1 := by
  obtain ⟨hp,hq⟩ : (Q.R (a.shift-b.shift))ᴴ * Q.R (a.shift-b.shift) = 1 ∧
      Q.R (a.shift-b.shift) * (Q.R (a.shift-b.shift))ᴴ = 1 := Q.labels.unitary _
  rw [step,pair_star,← map_mul,← map_mul,hp,hq,map_one]
  trivial

lemma step_spin {a b : Letter p} (h : a.site ≠ b.site) (v : Fin N → ℝ) :
    Commute (step Q h) (charge (V.act v)) :=
  pair_charge h ((Q.invariant_R _).act v)

lemma step_move [NeZero d] {a b : Letter p} (h : a.site ≠ b.site) (u : ℝ) :
    SemiconjBy (step Q h) (gate Q b u * gate Q a u) (gate Q a u * gate Q b u) := by
  have he := congrArg (triple (d := d) a.fresh b.fresh h) (yang_baxter
    Q.labels.continuous_op Q.labels.continuous_op Q.labels.continuous_op
    Q.labels.gate Q.labels.gate Q.labels.gate u a.shift b.shift)
  rw [map_mul, map_mul, map_mul, map_mul, triple_12, triple_13, triple_23, mul_assoc (pair h _)] at he
  exact he.symm

lemma step_free {a b : Letter p} (h : a.site ≠ b.site) (u : ℝ) {l : Word p}
    (ha : a.site ∉ l.map Letter.site) (hb : b.site ∉ l.map Letter.site) :
    Commute (step Q h) (row Q l u) := by
  apply Commute.list_prod_right
  intro M hM
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hM
  exact pair_disjoint h c.fresh a.fresh.symm (fun e => ha (List.mem_map.mpr ⟨c,hc,e.symm⟩))
    b.fresh.symm (fun e => hb (List.mem_map.mpr ⟨c,hc,e.symm⟩)) _ _

end Spectral

section Log

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F H : ℝ → Mat ι} {W : Mat ι}

lemma through_derivative (hf : Smooth F) (hh : Smooth H) (h : ∀ t, SemiconjBy W (F t) (H t))
    (n : ℕ) (u : ℝ) : SemiconjBy W (iteratedDeriv n F u) (iteratedDeriv n H u) := by
  have e := congrArg (fun f : ℝ → Mat ι => iteratedDeriv n f u)
    (funext fun t => (h t).eq)
  have a := iterated_linear (LinearMap.mul ℝ (Mat ι) W) hf n u
  have b := iterated_linear ((LinearMap.mul ℝ (Mat ι)).flip W) hh n u
  exact a.symm.trans (e.trans b)

lemma slide_partition {X Y : Mat ι} (hu : Wᴴ * W = 1) (hw : W * Wᴴ = 1)
    (hs : SemiconjBy W X Y) :
    partition X 1 = partition Y 1 := by
  have h := (Kpz.ThermalTransport.Auxiliary.slide_weight 1 hs).eq
  have he := congrArg (fun M => trace (Wᴴ * M)) h
  simp only [← Matrix.mul_assoc,hu,Matrix.one_mul] at he
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hw, Matrix.one_mul] at he
  exact he

end Log

variable [NeZero d] {l k : Word p} {W : ChainOp d L}

lemma through_log (h : ∀ u, SemiconjBy W (row Q l u) (row Q k u)) (u : ℝ) :
    SemiconjBy W (logarithm Q l u) (logarithm Q k u) := by
  have hd := through_derivative (smooth_row Q l) (smooth_row Q k) h 1 u
  rw [iteratedDeriv_one,iteratedDeriv_one] at hd
  apply hd.mul_right
  show W * _ = _ * W
  calc
    W * (row Q l u)ᴴ = (row Q k u)ᴴ * row Q k u * (W * (row Q l u)ᴴ) := by
      rw [(row_unitary Q k u).1,one_mul]
    _ = _ := by rw [mul_assoc (row Q k u)ᴴ, ← mul_assoc (row Q k u), ← (h u).eq,
      mul_assoc W, (row_unitary Q l u).2, mul_one]

lemma through_interaction (h : ∀ u, SemiconjBy W (row Q l u) (row Q k u)) (x : Flows) :
    SemiconjBy W (interaction Q l x) (interaction Q k x) := by
  rw [SemiconjBy, interaction_sum, interaction_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  have e := through_derivative (smooth_log Q l) (smooth_log Q k) (through_log Q h) n 0
  exact (e.smul_right Complex.I).smul_right (x n)

end Kpz.Yangian.BoundaryRow
