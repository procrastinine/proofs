import Kpz.ThermalDefect.Ratios
import Kpz.ThermalRegister.CutFixed

/-!
# Moving one incoming defect past another

The first register remains at the entrance while the second moves
all the way to the exit. Only the second register needs a train
identity. The matrices at complex rapidities need only be invertible.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

def sweep (R : Term κ d) (n : ℕ) :=
  ((lI n).map (fun i => thA i R)).prod

/-- Incoming perturbation for a product, in matrix multiplication order. -/
def incoming (X : Term ι d) (R Y : Term κ d) :=
  gB ι Y + gB ι (Ring.inverse R) * gA κ X * gB ι R

def outgoing (η : Bond d) (Z : Term κ d) (n : ℕ) :=
  free η κ n + thA (Fin.last n) Z

/-- The terms already include any coefficients from the Gibbs exponent. -/
structure Passage (η : Bond d) (R Y Z : Term κ d) : Prop where
  invertible : IsUnit R
  slide : ∀ᶠ n in atTop, SemiconjBy (sweep R (n+1)) (inserted η Y n) (outgoing η Z n)

variable {R W : Term κ d} {η : Bond d}

omit [NeZero d] in
lemma sweep_unit (h : IsUnit R) (n : ℕ) : IsUnit (sweep R n) := by
  apply List.prod_isUnit
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact h.map (thA i)

lemma incoming_mean [Nonempty ι] [Nonempty κ] (h : IsUnit R) (X : Term ι d) (Y : Term κ d) :
    ntr (incoming X R Y) = ntr X + ntr Y := by
  rw [incoming,ntr_add,ntr_hom,ntr_mul_comm,← Matrix.mul_assoc,← map_mul,
    Ring.mul_inverse_cancel _ h,map_one,Matrix.one_mul,ntr_hom,add_comm]

omit [NeZero d] in
lemma partition_intertwine {H K U : Matrix ι ι ℂ} (hu : IsUnit U) (hs : SemiconjBy U H K) :
    partition H 1 = partition K 1 := by
  let D : Conjugacy K H :=
    ⟨U,Ring.inverse U,Ring.mul_inverse_cancel _ hu,Ring.inverse_mul_cancel _ hu,hs.eq.symm⟩
  exact D.partition_eq.symm

omit [NeZero d] in
lemma sweep_first (h : IsUnit R) (X : Term ι d) (n : ℕ) :
    let A := eA2 κ (thA (0 : Fin (n+1)) X)
    let B := eB2 ι (thA (0 : Fin (n+1)) R)
    let B' := eB2 ι (thA (0 : Fin (n+1)) (Ring.inverse R))
    SemiconjBy (eB2 ι (sweep R (n+1))) (B' * A * B) A := by
  let V := ((((List.finRange n).map Fin.succ).reverse).map (fun i => thA i R)).prod
  have he : sweep R (n+1) = V * thA (0 : Fin (n+1)) R := by
    rw [sweep,lI,List.finRange_succ,List.reverse_cons,List.map_append,List.prod_append]
    simp [V]
  have hc : Commute (eA2 κ (thA (0 : Fin (n+1)) X)) (eB2 ι V) := by
    unfold V
    rw [map_list_prod]
    refine Commute.list_prod_right _ _ fun z hz => ?_
    simp only [List.mem_map,List.mem_reverse] at hz
    obtain ⟨_,⟨_,⟨a,_,rfl⟩,rfl⟩,rfl⟩ := hz
    exact comm_eA2_eB2 (Fin.succ_ne_zero a).symm X R
  dsimp only
  rw [SemiconjBy,he,map_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (eB2 ι _)
    (eB2 ι _),← map_mul,← map_mul (thA (0 : Fin (n+1))),Ring.mul_inverse_cancel _ h,map_one,map_one,
    Matrix.mul_one,← hc.eq,Matrix.mul_assoc]

lemma Passage.separate (h : Passage η R Y W) (X : Term ι d) :
    ∀ᶠ n in atTop, single η 1 (incoming X R Y) n =
      value η 1 (eA2 κ (thA (0 : Fin (n+1)) X) + eB2 ι (thA (Fin.last n) W)) := by
  filter_upwards [h.slide] with n hn
  have hc := (hn.map (eB2 ι)).add_right (sweep_first h.invertible X n)
  simp only [outgoing,inserted,free,map_add,eB2_site,add_assoc] at hc
  rw [add_comm (eB2 ι (thA (Fin.last n) W))] at hc
  rw [single,value,value,incoming,map_add,map_mul,map_mul,thA_gB,thA_gB,thA_gB,
    thA_gA,free,partition_intertwine ((sweep_unit h.invertible _).map (eB2 ι)) hc]

lemma Passage.at_end (h : Passage η R Y W) :
    ∀ᶠ n in atTop, value η 1 (thA (Fin.last n) W) = single η 1 Y n := by
  filter_upwards [h.slide] with n hn
  exact congrArg (· / partition (free η κ n) 1)
    (partition_intertwine (sweep_unit h.invertible _) hn).symm

lemma of_fixed {R : Gate κ d} (T : Train η R) (Y W : Term κ d)
    (hy : ∀ n, T.C n false = thA 0 Y) (hw : ∀ n, T.C n true = thA (Fin.last n) W) :
    Passage η R.R Y W where
  invertible := isUnit_iff_exists_inv.mpr ⟨R.Rᴴ,R.unit_right⟩
  slide := by
    filter_upwards with n
    have h := T.slide n
    rw [hy,hw] at h
    exact h

end Kpz.ThermalDefect
