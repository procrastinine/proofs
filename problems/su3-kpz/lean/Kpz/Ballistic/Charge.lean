import Kpz.Ballistic.EndWeight
import Kpz.ThermalRegister.CutImagCharge

/-!
# Transport of a charge through a prefix

At a cut the incoming charge includes the register. Pushing it
forward by the full pass leaves the physical prefix unchanged, plus
the register observable propagated by the remaining gates.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}

def localCharge (Q : Matrix α α ℂ) (q : One d) : Term α d :=
  auxHom α _ Q + siteHom α _ q

def chargeOn (Q : Matrix α α ℂ) (q : One d) (s : Finset (Fin n)) : Joint α d n :=
  auxHom α _ Q + siteHom α _ (∑ j ∈ s, loc j q)

def fullCharge (Q : Matrix α α ℂ) (q : One d) (n : ℕ) :=
  chargeOn Q q (univ : Finset (Fin n))

omit [Nonempty α] [NeZero d] in
lemma charge_herm (hQ : Qᴴ = Q) (hq : qᴴ = q) (s : Finset (Fin n)) :
    (chargeOn Q q s)ᴴ = chargeOn Q q s := by
  simp only [chargeOn,conjTranspose_add,conjTranspose_auxHom,conjTranspose_siteHom,
    conjTranspose_sum,conjTranspose_loc,hq,hQ]

omit [Nonempty α] [NeZero d] in
lemma charge_comm (hc : Commute X (localCharge Q q)) {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ s) : Commute (thA i X) (chargeOn Q q s) := by
  have hl := hc.map (thA i)
  rw [localCharge,map_add,thA_aux,thA_site] at hl
  rw [chargeOn,← add_sum_erase _ _ hi,map_add,← add_assoc]
  apply hl.add_right
  refine (commute_siteHom_thA (j:=i) ?_ X).symm
  exact fun a b => (Commute.sum_left _ _ _ fun j hj =>
    (show Commute (loc j q) (loc i (eu a b)) from loc_comm (mem_erase.mp hj).1 _ _)).eq

omit [Nonempty α] [NeZero d] in
lemma charge_prefix (hc : Commute R.R (localCharge Q q)) {s : Finset (Fin n)}
    (k : ℕ) (hs : ∀ i : Fin n, i.val < k → i ∈ s) :
    Commute (R.Uk k) (chargeOn Q q s) := by
  induction k with
  | zero => rw [Gate.Uk]; exact Commute.one_left _
  | succ k ih =>
    rw [Gate.Uk]
    split
    · exact (charge_comm hc (hs _ (by simp))).mul_left (ih fun i hi => hs i (by omega))
    · exact ih fun i hi => hs i (by omega)

omit [Nonempty α] [NeZero d] in
lemma charge_pass (hc : Commute R.R (localCharge Q q)) (n : ℕ) :
    Commute R.Ug (fullCharge Q q n) := by
  rw [← R.Uk_eq_Ug]
  exact charge_prefix hc _ (fun i _ => mem_univ i)

omit [Nonempty α] [NeZero d] in
lemma suffix_comm (R : Gate α d) (q : One d) (j : Fin n) (m : ℕ) :
    Commute (R.Pk j.val m) (siteHom α _ (left j q)) := by
  induction m with
  | zero => rw [Gate.Pk]; exact Commute.one_left _
  | succ m ih =>
    rw [Gate.Pk]
    apply Commute.mul_left _ ih
    split
    · rename_i h
      refine (R.commute_siteHom_Rg ?_).1.symm
      intro a b
      unfold left
      exact (Commute.sum_left _ _ _ fun i hi =>
        (show Commute (loc i q) (loc ⟨j.val+m,h⟩ (eu a b)) from
          loc_comm (ne_of_lt (show i.val < j.val + m from lt_of_lt_of_le (show i < j from mem_Iio.mp hi) (Nat.le_add_right _ _))) _ _)).eq
    · exact Commute.one_left _

lemma prefix_slide (hc : Commute R.R (localCharge Q q)) (j : Fin n) :
    chargeOn Q q (Iio j) =
      R.Ugᴴ * siteHom α _ (left j q) * R.Ug + record R Q n j.val := by
  have hu : Commute (R.Uk j.val) (chargeOn Q q (Iio j)) :=
    charge_prefix hc _ fun i hi => mem_Iio.mpr hi
  have hv : R.Ug (r:=n) = R.Pk j.val (n-j.val) * R.Uk j.val := by
    rw [← R.Uk_add,Nat.add_sub_of_le j.isLt.le,R.Uk_eq_Ug]
  have he : siteHom α _ (left j q) * R.Ug =
      R.Ug * ((R.Uk j.val)ᴴ * siteHom α _ (left j q) * R.Uk j.val) := by
    rw [hv,← Matrix.mul_assoc,(suffix_comm R q j _).symm.eq]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (R.Uk _) (R.Uk _)ᴴ,(R.Uk_unitary j.val).2,Matrix.one_mul]
  rw [Matrix.mul_assoc,he,← Matrix.mul_assoc,R.Ug_unitary.1,Matrix.one_mul,
    record,← Matrix.add_mul,← Matrix.mul_add,add_comm (siteHom _ _ _)]
  change _ = (R.Uk j.val)ᴴ * chargeOn Q q (Iio j) * R.Uk j.val
  rw [Matrix.mul_assoc,← hu.eq,← Matrix.mul_assoc,(R.Uk_unitary _).1,Matrix.one_mul]


omit [Nonempty α] [NeZero d] in
lemma charge_split (Q : Matrix α α ℂ) (q : One d) (j : Fin n) :
    fullCharge Q q n = chargeOn Q q (Iio j) + siteHom α _ (Kpz.Yangian.right j q) := by
  have hs : (Iio j)ᶜ = Ici j := by ext i; simp
  rw [fullCharge,chargeOn,chargeOn,Kpz.Yangian.right,← hs,add_assoc,← map_add,sum_add_sum_compl]

omit [Nonempty α] [NeZero d] in
lemma aux_commutes (P : Matrix α α ℂ) (A : Obs d n) :
    Commute (auxHom α _ P) (siteHom α _ A) := aux_site_comm P A

omit [Nonempty α] in
lemma energy_charge (hc : η.Conserves q) (Q : Matrix α α ℂ) (n : ℕ) :
    Commute (free η α n) (fullCharge Q q (n+1)) :=
  (aux_commutes _ _).symm.add_right ((η.HZ_comm_total hc 0 (n+1)).map (siteHom α _))

omit [Nonempty α] [NeZero d] in
lemma charge_charge (hP : Commute P Q) (hp : Commute ψ q) (n : ℕ) :
    Commute (fullCharge P ψ n) (fullCharge Q q n) := by
  refine ((hP.map (auxHom α _)).add_right (aux_commutes _ _)).add_left
    ((aux_commutes _ _).symm.add_right (Commute.map ?_ (siteHom α _)))
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  by_cases he : i = j
  · subst j
    change loc i ψ * loc i q = loc i q * loc i ψ
    rw [loc_mul_loc,loc_mul_loc,hp.eq]
  · exact loc_comm he _ _

end Kpz.Ballistic
