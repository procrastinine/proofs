import Kpz.ThermalPressure.KernelMetric
import Kpz.ThermalRegister.CutCompression

/-!
# Local observables at a cut

A local observable carried through a row is changed only by the gates
near the cut. After this reduction the number of gates does not depend on
the length of the interval, and the observable is holomorphic in the
rapidities together with the gates.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Runs
variable {d n r : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- The product of one matrix over a list of sites. -/
def run (l : List (Fin n)) (X : Term α d) : Joint α d n := (l.map fun i => thA i X).prod

lemma run_cons (i : Fin n) (l : List (Fin n)) (X : Term α d) :
    run (i::l) X = thA i X * run l X := by rw [run,List.map_cons,List.prod_cons]; rfl

lemma run_star (l : List (Fin n)) (X : Term α d) : (run l X)ᴴ = run l.reverse Xᴴ := by
  rw [run,conjTranspose_list_prod,run,List.map_map,← List.map_reverse]
  congr 2
  funext i
  exact (thA_conjTranspose i X).symm

lemma run_turn {L D : Matrix α α ℂ} (h : D * L = 1) (h' : L * D = 1) (l : List (Fin n))
    (X : Term α d) : run l (auxHom α (Fin d) L * X * auxHom α (Fin d) D) =
      auxHom α (Cfg d n) L * run l X * auxHom α (Cfg d n) D := by
  induction l with
  | nil => simp [run,← map_mul,h']
  | cons i l ih =>
    rw [run_cons,run_cons,ih]
    simp only [map_mul,thA_aux]
    have he : auxHom α (Cfg d n) D * auxHom α (Cfg d n) L = 1 := by rw [← map_mul,h,map_one]
    calc
      _ = auxHom α (Cfg d n) L * thA i X * (auxHom α (Cfg d n) D * auxHom α (Cfg d n) L) *
          run l X * auxHom α (Cfg d n) D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [he,Matrix.mul_one,Matrix.mul_assoc _ (thA i X)]

lemma run_norm [NeZero d] [Nonempty α] {M : ℝ} (hm : 1 ≤ M) {X : Term α d} (hx : ‖X‖ ≤ M) :
    ∀ l : List (Fin n), l.length ≤ r → ‖run l X‖ ≤ M^r := by
  intro l hl
  refine le_trans ?_ (pow_le_pow_right₀ hm hl)
  clear hl
  induction l with
  | nil =>
    rw [run,List.map_nil,List.prod_nil,List.length_nil,pow_zero]
    exact norm_one.le
  | cons i l ih =>
    rw [run_cons,List.length_cons,pow_succ']
    exact (norm_mul_le _ _).trans (mul_le_mul ((term_norm i X).trans hx) ih (norm_nonneg _)
      (zero_le_one.trans hm))

lemma pk_run (R : Gate α d) (k l : ℕ) : R.Pk (r:=n) k l = run (lr n k l).reverse R.R :=
  pk_list R k l

lemma lr_length (n b m : ℕ) : (lr n b m).length ≤ m := by
  induction m with
  | zero => simp [lr]
  | succ m ih =>
    rw [lr]
    split
    · rw [List.length_append,List.length_singleton]; omega
    · omega

lemma pk_add [NeZero d] [Nonempty α] (R : Gate α d) (k a b : ℕ) :
    R.Pk (r:=n) k (a+b) = R.Pk (k+a) b * R.Pk k a := by
  have h := R.Uk_add (r:=n) k (a+b)
  rw [← add_assoc,R.Uk_add (k+a) b,R.Uk_add k a,← Matrix.mul_assoc] at h
  have hu := (R.Uk_unitary (r:=n) k).2
  calc
    _ = R.Pk k (a+b) * R.Uk k * (R.Uk k)ᴴ := by rw [Matrix.mul_assoc,hu,Matrix.mul_one]
    _ = _ := by rw [← h,Matrix.mul_assoc,hu,Matrix.mul_one]

end Runs

section Fields
variable {d r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

omit [NeZero d] [Nonempty α] in
lemma StripField.run {n : ℕ} {F : ℂ → ℂ → Term α d} (h : StripField F) (l : List (Fin n)) :
    StripField (fun w z => Kernel.run l (F w z)) := by
  induction l with
  | nil => exact StripField.const 1
  | cons i l ih =>
    simp only [run_cons]
    exact (h.hom (thA i)).mul ih

namespace Observables

omit [NeZero d] [Nonempty α] in
lemma mul {A B : ∀ n, ℂ → ℂ → Joint α d (edges n+1)} (ha : Observables A) (hb : Observables B) :
    Observables (fun n w z => A n w z * B n w z) where
  field n := (ha.field n).mul (hb.field n)
  bounded a h b h' := by
    obtain ⟨U,hU,V,hV,M,hM⟩ := ha.bounded a h b h'
    obtain ⟨U',hU',V',hV',M',hM'⟩ := hb.bounded a h b h'
    refine ⟨U ∩ U',inter_mem hU hU',V ∩ V',inter_mem hV hV',M*M',fun n w hw z hz => ?_⟩
    have h₁ := hM n w hw.1 z hz.1
    exact (norm_mul_le _ _).trans (mul_le_mul h₁ (hM' n w hw.2 z hz.2) (norm_nonneg _)
      ((norm_nonneg _).trans h₁))

omit [NeZero d] [Nonempty α] in
lemma fixed {B : ∀ n, Joint α d (edges n+1)} (h : ∃ M, ∀ n, ‖B n‖ ≤ M) :
    Observables (fun n _ _ => B n) where
  field n := StripField.const _
  bounded _ _ _ _ := by
    obtain ⟨M,hM⟩ := h
    exact ⟨_,univ_mem,_,univ_mem,M,fun n _ _ _ _ => hM n⟩

lemma run {F : ℂ → ℂ → Term α d} (h : StripField F) {l : ∀ n, List (Fin (edges n+1))}
    (hl : ∀ n, (l n).length ≤ r) : Observables (fun n w z => Kernel.run (l n) (F w z)) where
  field n := h.run _
  bounded a ha b hb := by
    obtain ⟨U,hU,V,hV,hm⟩ := h.local_bound ha hb
    exact ⟨U,hU,V,hV,(‖F a b‖+1)^r,fun n w hw z hz =>
      run_norm (le_add_of_nonneg_left (norm_nonneg _)) (hm w hw z hz) _ (hl n)⟩

end Observables
end Fields

section Box
variable {d r n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  (η : Bond d) (β : ℝ)

/-- A local observable minus its mean on the finite chain. -/
def box (v : Loc d) (n : ℕ) : Obs d (edges n+1) :=
  inBox n 0 v - gibbs (chainH η n) β (inBox n 0 v) • 1

lemma box_central {v : Loc d} (hv : Supported v r) (n : ℕ) : Central n r (box η β v n) := by
  obtain ⟨h₁,h₂⟩ := fixed_central hv n
  exact ⟨fun i hi => (siteMU i).comm_sub (h₁ i hi) ((siteMU i).comm_smul _ (siteMU i).comm_one),
    fun i hi => (siteMU i).comm_sub (h₂ i hi) ((siteMU i).comm_smul _ (siteMU i).comm_one)⟩

lemma box_size (v : Loc d) : ∃ M, ∀ n, ‖box η β v n‖ ≤ M := by
  obtain ⟨r,hr⟩ := v.2
  let K := (d:ℝ)^(2*r+1) * ‖v‖
  have hb : ∀ᶠ n in atTop, ‖box η β v n‖ ≤ K + K := by
    filter_upwards [eventually_ge_atTop r] with n hn
    have h : ‖inBox n 0 v‖ ≤ K := by
      have h' := (show Supported v r from hr).op_norm n 0 (by omega)
      rwa [Nat.cast_zero,neg_zero] at h'
    refine (norm_sub_le _ _).trans (add_le_add h ?_)
    rw [norm_smul,norm_one,mul_one]
    exact (norm_gibbs_le _ _ _ (η.HZ_conjTranspose _ _)).trans h
  obtain ⟨M,hM⟩ := (isBoundedUnder_of_eventually_le hb).bddAbove_range
  exact ⟨M,fun n => hM (Set.mem_range_self n)⟩

lemma box_bound (α : Type) [Fintype α] [DecidableEq α] [Nonempty α] (v : Loc d) :
    ∃ M, ∀ n, ‖siteHom α (Cfg d (edges n+1)) (box η β v n)‖ ≤ M := by
  obtain ⟨M,hM⟩ := box_size η β v
  exact ⟨M,fun n => (norm_siteHom _ _).trans (hM n)⟩

/-- The gates between the edge of the observable and the cut. -/
def headRun (r n : ℕ) : List (Fin (edges n+1)) := (lr (edges n+1) (n+1-r) (r+1)).reverse

def tailRun (r n : ℕ) : List (Fin (edges n+1)) := (lr (edges n+1) (n+2) r).reverse

lemma headRun_length : (headRun r n).length ≤ r+1 := by
  rw [headRun,List.length_reverse]; exact lr_length _ _ _

lemma tailRun_length : (tailRun r n).length ≤ r+1 := by
  rw [tailRun,List.length_reverse]; exact (lr_length _ _ _).trans (Nat.le_succ r)

omit [NeZero d] [Nonempty α] in
lemma turn_fixed {ι : Type} [Fintype ι] [DecidableEq ι] {U X : Matrix ι ι ℂ} (hu : U * Uᴴ = 1)
    (h : Commute U X) : turnBy U X = X := by
  rw [turnBy,h.eq,Matrix.mul_assoc,hu,Matrix.mul_one]

omit [NeZero d] [Nonempty α] in
lemma list_commutes (Z : Gate α d) (l : List (Fin n)) {A : Obs d n}
    (h : ∀ i ∈ l, (siteMU i).Comm A) : Commute (Z.Ul l) (siteHom α _ A) := by
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact (Z.commute_siteHom_Rg (h i hi)).1.symm

lemma near_head (Z : Gate α d) {A : Obs d (edges n+1)} (hA : Central n r A) (hn : r ≤ n) :
    turnBy (Z.Uk (n+2)) (siteHom α _ A) = turnBy (run (headRun r n) Z.R) (siteHom α _ A) := by
  have hs : n+2 = (n+1-r) + (r+1) := by omega
  have hc : Commute (Z.Uk (r:=edges n+1) (n+1-r)) (siteHom α _ A) := by
    rw [Gate.Uk_eq_Ul]
    exact list_commutes Z _ fun i hi => hA.2 i (lk_lt _ i hi)
  rw [show Z.Uk (r:=edges n+1) (n+2) = Z.Pk (n+1-r) (r+1) * Z.Uk (n+1-r) by
    rw [← Z.Uk_add,← hs],← turnBy_comp,turn_fixed (Z.Uk_unitary _).2 hc,pk_run]
  rfl

lemma near_tail (Z : Gate α d) {A : Obs d (edges n+1)} (hA : Central n r A) (hn : r ≤ n) :
    turnBy (tailRow Z (n+2))ᴴ (siteHom α _ A) =
      turnBy (run (tailRun r n) Z.R)ᴴ (siteHom α _ A) := by
  have hs : edges n + 1 - (n+2) = r + (edges n + 1 - (n+2) - r) := by unfold edges; omega
  have hc : Commute (Z.Pk (r:=edges n+1) (n+2+r) (edges n+1-(n+2)-r)) (siteHom α _ A) := by
    rw [pk_list]
    refine list_commutes Z _ fun i hi => hA.1 i ?_
    have h := (lr_mem _ i (List.mem_reverse.mp hi)).1
    omega
  have hu : (Z.Pk (r:=edges n+1) (n+2+r) (edges n+1-(n+2)-r))ᴴ *
      Z.Pk (r:=edges n+1) (n+2+r) (edges n+1-(n+2)-r) = 1 := by
    rw [pk_list]; exact (Z.Ul_unitary _).1
  have hc' := comm_conjTranspose_of_unitary (mul_eq_one_comm.mp hu) hc
  rw [tailRow,hs,pk_add,conjTranspose_mul,← turnBy_comp,
    turn_fixed (by rw [conjTranspose_conjTranspose]; exact hu) hc',pk_run]
  rfl

end Box
end Kpz.ThermalPressure.Kernel
