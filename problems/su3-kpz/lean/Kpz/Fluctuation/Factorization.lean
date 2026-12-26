import Kpz.Fluctuation.Inclusion

/-!
# A product formula for spin waves

On a prefix, each site sees the same rotation. Factoring the wave
over sites preserves the order of the rotations within each site,
so this description also applies to products of overlapping waves.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Singlet

lemma ntr_tensor (X : Fin n → Mat (Fin d)) :
    ntr (tpv X) = ∏ j, ntr (X j) := by
  simp only [ntr,trace_tpv,Finset.prod_mul_distrib,Finset.prod_const,card_univ,
    Fintype.card_fin,Cfg,Fintype.card_fun,Nat.cast_pow,inv_pow]

omit [NeZero d] in
lemma exp_at (i : Fin n) (q : Mat (Fin d)) (t : ℝ) :
    expI (loc i q) t = loc i (expI q t) := by
  simp only [expI,← Complex.coe_smul,smul_smul]
  exact rotC_loc _ _ _

omit [NeZero d] in
lemma tensor_subset (s : Finset (Fin n)) (q : Mat (Fin d)) (t : ℝ) :
    expI (∑ i ∈ s, loc i q) t = tpv (fun i => if i ∈ s then expI q t else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [expI,tpv_one]
  | @insert i s hi ih =>
    have h : Commute (loc i q) (∑ j ∈ s, loc j q) :=
      Commute.sum_right _ _ _ fun j hj => loc_comm (by rintro rfl; contradiction) _ _
    rw [sum_insert hi,Kpz.TraceState.expI_add_matrix h,exp_at,ih,← tpv_update_one,tpv_mul]
    congr 1
    funext j
    by_cases hji : j = i
    · subst j; simp [hi]
    · simp [hji]

omit [NeZero d] in
lemma tensor_prefix (h : k ≤ n) (q : Mat (Fin d)) (t : ℝ) :
    wave h q t = tpv (fun i => if i.val < k then expI q t else 1) := by
  let s := univ.image (Fin.castLE h)
  have hm (i : Fin n) : i ∈ s ↔ i.val < k := by
    simp only [s,mem_image,mem_univ,true_and]
    exact ⟨by rintro ⟨j,rfl⟩; exact j.isLt,fun hi => ⟨⟨_,hi⟩,rfl⟩⟩
  have ht := tensor_subset s q t
  simp only [hm] at ht
  rw [← ht,show s = _ from rfl,sum_image (Fin.castLE_injective h).injOn]
  rfl

structure Pulse (d : ℕ) (L : ℕ → ℕ) where
  M : ℕ → ℕ
  fits : ∀ N, M N ≤ L N
  length : ℝ
  scales : Tendsto (scale M) atTop (𝓝 length)
  q : Mat (Fin d)
  herm : qᴴ = q
  centered : ntr q = 0

namespace Pulse

def act (p : Pulse d L) (N : ℕ) := wave (p.fits N) p.q (N:ℝ)⁻¹

def localAct (p : Pulse d L) (N j : ℕ) :=
  if j < p.M N then expI p.q (N:ℝ)⁻¹ else 1

def product (l : List (Pulse d L)) (N : ℕ) := (l.map (fun p => p.act N)).prod

def localProduct (l : List (Pulse d L)) (N j : ℕ) := (l.map (fun p => p.localAct N j)).prod

omit [NeZero d] in
lemma tensor_product (l : List (Pulse d L)) (N : ℕ) :
    product l N = tpv (fun j => localProduct l N j.val) := by
  induction l with
  | nil => exact tpv_one.symm
  | cons p l ih =>
    change p.act N * product l N = _
    rw [act,tensor_prefix,ih,tpv_mul]
    rfl

theorem site_factorization (l : List (Pulse d L)) (N : ℕ) :
    ntr (product l N) = ∏ j ∈ range (L N), ntr (localProduct l N j) := by
  rw [tensor_product,ntr_tensor]
  exact Fin.prod_univ_eq_prod_range (fun j => ntr (localProduct l N j)) _

end Pulse

end Kpz.Fluctuation
