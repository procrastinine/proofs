import Kpz.ThermalCorrected.PowerMoment

/-!
# Moments of weighted connected collections of cells

A factor strictly smaller than one per join controls the total number
of cells. We choose this factor after an exponential tilt so that all
polynomial moments in the total length are finite as well.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {m n : ℕ} {q r : ℝ}

abbrev Cluster (m : ℕ) := Cell m × List (Cell m)

namespace Cluster

variable {L : Law}

def chain (w : Cluster m) := w.1 :: w.2
def size (w : Cluster m) := duration Cell.size (chain w)
def links (w : Cluster m) := w.2.length
def mass (L : Law) (w : Cluster m) := weight (Cell.prob L) (chain w)
def base (L : Law) (w : Cluster m) := if links w = 0 then mass L w else 0

lemma lower (w : Cluster m) : 1 ≤ size w := by
  have := Cell.lower w.1
  rw [size,chain,duration,List.map_cons,List.sum_cons]
  omega

lemma nonnegative (L : Law) (w : Cluster m) : 0 ≤ mass L w :=
  weight_nonneg (fun x => (Cell.positive L x).le) _

lemma base_nonneg (L : Law) (w : Cluster m) : 0 ≤ base L w := by
  unfold base
  split
  · exact nonnegative L w
  · exact le_rfl

lemma geometric (L : Law) (x q : ℝ) (w : List (Cell m)) :
    weight (fun i => Cell.prob L i * x^(Cell.size i)*q) w =
      weight (Cell.prob L) w * q^w.length * x^(duration Cell.size w) := by
  induction w with
  | nil => simp [weight,duration]
  | cons i w ih =>
    simp only [duration,List.map_cons,List.sum_cons,List.length_cons,pow_succ,pow_add,
      weight,List.prod_cons] at ih ⊢
    rw [ih];ring

theorem exponential (L : Law) (m : ℕ) :
    ∃ q x : ℝ, 0 < q ∧ q < 1 ∧ 1 < x ∧
      Summable (fun w : Cluster m => mass L w * q^(links w) * x^(size w)) := by
  obtain ⟨x,hx,hs⟩ := Cell.exponential L m
  let p := fun i : Cell m => Cell.prob L i * x^(Cell.size i)
  have hp (i : Cell m) : 0 ≤ p i := mul_nonneg (Cell.positive L i).le (by positivity)
  let Z := ∑' i, p i
  have hZ : 0 ≤ Z := tsum_nonneg hp
  let q := (2 + Z)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hqZ : Z*q < 1 := by
    unfold q
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  have ht := list_mass (fun i => mul_nonneg (hp i) hq.le)
    (show HasSum (fun i => p i*q) (Z*q) from hs.hasSum.mul_right q) hqZ
  refine ⟨q,x,hq,hq',hx,(independent hp (fun w => weight_nonneg
    (fun i => mul_nonneg (hp i) hq.le) w) hs.hasSum ht).summable.congr ?_⟩
  intro w
  change p w.1 * weight (fun i => Cell.prob L i * x^(Cell.size i)*q) w.2 = _
  rw [geometric]
  simp only [mass,size,links,chain,weight,List.map_cons,List.prod_cons,duration,List.sum_cons,
    pow_add,p]
  ring

structure Rates (L : Law) (m : ℕ) where
  q : ℝ
  c : ℝ
  pos : 0 < q
  small : q < 1
  tilt : 0 < c
  moment : ∀ k : ℕ, Summable
    (fun w : Cluster m => mass L w * q^(links w) * Real.exp (c*size w) * (size w:ℝ)^k)

theorem rates (L : Law) (m : ℕ) : Nonempty (Rates L m) := by
  obtain ⟨q,x,hq,hq',hx,ht⟩ := exponential L m
  obtain ⟨y,hy,hxy⟩ := exists_between hx
  refine ⟨q,Real.log y,hq,hq',Real.log_pos hy,fun k => ?_⟩
  simp_rw [mul_comm (Real.log y),Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans hy)]
  exact power_moment (fun w => mul_nonneg (nonnegative L w) (pow_nonneg hq.le _))
    ht (zero_lt_one.trans hy) hxy k

lemma base_at (L : Law) (w : Cluster m) :
    base L w = Cell.prob L w.1 * (if w.2 = [] then 1 else 0) := by
  rcases w with ⟨i,_|⟨j,t⟩⟩ <;> simp [base,links,mass,chain,weight]

theorem base_sum (L : Law) (m : ℕ) : HasSum (fun w : Cluster m => base L w) 1 := by
  let f := fun t : List (Cell m) => if t = [] then (1:ℝ) else 0
  have hf : HasSum f 1 := hasSum_ite_eq [] 1
  have hp (t) : 0 ≤ f t := by simp [f];split <;> simp
  have h := independent (fun i => (Cell.positive L i).le) hp (Cell.normalized L m) hf
  rw [mul_one] at h
  exact h.congr_fun fun w => base_at L w

lemma extend_single {I J : Type} [DecidableEq J] (j : J) {p : I → ℝ} (hp : HasSum p r) :
    HasSum (fun w : I × J => p w.1 * (if w.2 = j then 1 else 0)) r := by
  let q := fun i : J => if i = j then (1:ℝ) else 0
  have ht : HasSum q 1 := hasSum_ite_eq j 1
  have h : Summable (fun w : I × J => p w.1 * q w.2) :=
    summable_mul_of_summable_norm (f:=p) (g:=q) hp.summable.norm ht.summable.norm
  exact (mul_one r) ▸ hp.mul ht h

theorem base_moment {g : Cell m → ℝ} (hg : HasSum (fun i => Cell.prob L i * g i) r) :
    HasSum (fun w : Cluster m => base L w * g w.1) r := by
  refine (extend_single ([] : List (Cell m)) hg).congr_fun ?_
  intro w
  rw [base_at,mul_right_comm]

end Cluster

end Kpz.ThermalTransport.FiniteRow.Renewal
