import Kpz.ThermalRegister.TraceDefect
import Kpz.ThermalVertex.Coefficients

/-!
# Tracing a register as it crosses a finite row of sites

The loss per site uses the physical dimension and a commutator norm
of two entries on the new register. All older registers are allowed in
the test and the Hamiltonian.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalVertex

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

/-- Dimension-free in the register. Adjoining the gate reverses the
commutator, so both orientations have the same bound. -/
def EntryControl (R : Gate α d) (ε : ℝ) : Prop :=
  ∀ i j k l : Fin d,
    ‖entry i j R.Rᴴ * entry k l R.R - entry k l R.R * entry i j R.Rᴴ‖ ≤ ε

namespace EntryControl

theorem dagger (h : EntryControl R ε) : EntryControl R.dagger ε := by
  intro i j k l
  rw [Gate.dagger_R,conjTranspose_conjTranspose,norm_sub_rev]
  exact h k l i j

def factor (d : ℕ) (ε : ℝ) := 1 + FreshGate.loss (Fin d × Fin d) ε

lemma factor_one (d : ℕ) (he : 0 ≤ ε) : 1 ≤ factor d ε :=
  le_add_of_nonneg_right (FreshGate.loss_nonneg _ he)

lemma entry_adj (R : Gate α d) (i j : Fin d) :
    (entry i j R.R)ᴴ = entry j i R.Rᴴ := rfl

lemma lift (h : EntryControl R ε) (γ : Type) [Fintype γ] [DecidableEq γ]
    (n : ℕ) (i j k l : Fin d) :
    let f := fun M => auxHom (α × γ) (Cfg d n) (auxHom α γ M)
    ‖(f (entry i j R.R))ᴴ * f (entry k l R.R) -
        f (entry k l R.R) * (f (entry i j R.R))ᴴ‖ ≤ ε := by
  dsimp only
  simp only [conjTranspose_auxHom,entry_adj,← map_mul,← map_sub]
  exact (norm_register _).trans ((norm_register _).trans (h j i k l))

lemma gate (h : EntryControl R ε) (H Y : Joint γ d n)
    {X : Joint (α × γ) d n} {i : Fin n} (hx : (SU (α × γ) i).Comm X) :
    FreshGate (eB2 α H) (eA2 γ (R.Rg i)) (eB2 α Y) X
      (fun p : Fin d × Fin d =>
        auxHom (α × γ) _ (auxHom α γ (entry p.1 p.2 R.R)))
      (fun p => siteHom (α × γ) _ (loc i (eu p.1 p.2))) ε := by
  have hu := left_unit (γ := γ) (R.Rg_unitary i).1
  refine ⟨?_,mul_eq_one_comm.mp hu,hu,fun _ => commute_eB2 H _,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Gate.Rg,place_entries]
    simp only [map_sum,map_mul,eA2_aux,eA2_site]
  · intro p
    rw [conjTranspose_auxHom,conjTranspose_auxHom]
    exact commute_eB2 H _
  · intro p
    rw [conjTranspose_auxHom,conjTranspose_auxHom,← eB2_conjTranspose]
    exact commute_eB2 _ _
  · exact fun _ => SU_comm_siteHom hx _
  · intro p
    rw [conjTranspose_siteHom,conjTranspose_loc]
    exact SU_comm_siteHom hx _
  · intro p q
    rw [conjTranspose_auxHom,conjTranspose_siteHom,← map_mul]
    exact (aux_site_comm _ _).symm
  · intro p
    rw [← thA_site]
    exact (norm_vertex _ _).trans ((norm_siteHom _ _).trans (norm_eu_le _ _))
  · exact fun _ _ => h.lift γ n _ _ _ _

lemma dagger_row (R : Gate α d) (L : List (Fin n)) :
    (R.Ul L)ᴴ = R.dagger.Ul L.reverse := by
  induction L with
  | nil => rw [Gate.Ul_nil,conjTranspose_one,List.reverse_nil,Gate.Ul_nil]
  | cons i L ih =>
    rw [Gate.Ul_cons,conjTranspose_mul,ih,List.reverse_cons,Gate.Ul_append,
      Gate.Ul_cons,Gate.Ul_nil,Matrix.mul_one,Gate.Rg,Gate.Rg,Gate.dagger_R,thA_conjTranspose]

variable [NeZero d] [Nonempty α] [Nonempty γ]

theorem row (h : EntryControl R ε) (he : 0 ≤ ε) (β : ℝ)
    (H Y : Joint γ d (n+1)) (hh : Hᴴ = H) (X : Joint (α × γ) d (n+1))
    (L : List (Fin (n+1))) (hl : L.Nodup) (hx : ∀ i ∈ L, (SU (α × γ) i).Comm X) :
    TraceBound (eB2 α H) β (eB2 α Y) X (turnBy (eA2 γ (R.Ul L)) X)
      (factor d ε ^ L.length) := by
  induction L with
  | nil =>
    rw [Gate.Ul_nil,map_one,turnBy,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
      List.length_nil,pow_zero]
    exact TraceBound.refl _ _ _ _
  | cons i L ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hl
    have hm := ih ht (fun j hj => hx j (List.mem_cons_of_mem _ hj))
    have hu := (R.comm_Ul_of_ne (j := i) L (fun j hj heq => hi (heq ▸ hj))).1
    have hn := h.gate H Y (site_turn (hx i List.mem_cons_self) (site_first (γ:=γ) hu))
    rw [Gate.Ul_cons,map_mul,← turnBy_comp,List.length_cons,pow_succ']
    exact hm.trans (hn.bound β (by rw [← eB2_conjTranspose,hh]) he)

end EntryControl

theorem TraceBound.weaken {ι : Type} [Fintype ι] [DecidableEq ι] {H X Y W : Matrix ι ι ℂ}
    {L M : ℝ} (h : TraceBound H β Y X W L) (hle : L ≤ M) :
    TraceBound H β Y X W M :=
  ⟨h.one.trans hle,h.size.trans (mul_le_mul_of_nonneg_right hle (thermalNorm_nonneg _ _ _)),
    h.diff.trans (mul_le_mul_of_nonneg_right (sub_le_sub hle le_rfl)
      (mul_nonneg (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)))⟩

variable [NeZero d] [Nonempty α] [Nonempty γ]

open EntryControl in
/-- Both halves of the cut use the same quantitative bound. -/
theorem EntryControl.sweep (h : EntryControl R ε) (he : 0 ≤ ε) (β : ℝ)
    (H Y : Joint γ d (n+1)) (hh : Hᴴ = H) (X : Joint (α × γ) d (n+1))
    (b : Bool) (hk : k ≤ n+1) (hx : Half (!b) k X) :
    TraceBound (eB2 α H) β (eB2 α Y) X (turnBy (eA2 γ (outward R b k)) X)
      (factor d ε ^ (n+1)) := by
  cases b
  · have g := h.dagger.row he β H Y hh X (lk (n+1) k).reverse
      (List.nodup_reverse.mpr (lk_nodup _)) (fun i hi =>
        hx i (lk_lt k i (List.mem_reverse.mp hi)))
    rw [List.length_reverse,lk_length _ hk] at g
    rw [outward,ite_eq_right (by decide),Gate.Uk_eq_Ul,dagger_row]
    exact g.weaken (pow_le_pow_right₀ (factor_one _ he) hk)
  · have g := h.row he β H Y hh X (lr (n+1) k (n+1-k)).reverse
      (List.nodup_reverse.mpr (lr_nodup _)) (fun i hi =>
        hx i (lr_mem _ i (List.mem_reverse.mp hi)).1)
    rw [List.length_reverse,lr_length _ (by omega)] at g
    rw [outward,ite_eq_left (by decide),tailRow,pk_list]
    exact g.weaken (pow_le_pow_right₀ (factor_one _ he) (by omega))

end Kpz.ThermalTransport.Auxiliary
