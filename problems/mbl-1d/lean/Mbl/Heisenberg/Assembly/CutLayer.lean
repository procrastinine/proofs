module

public import Mbl.Heisenberg.Assembly.CoreLayer

/-!
# Simultaneous rotation of the clean cuts

The selected strips are disjoint, so the local changes of basis can be
combined without altering any of the free terms. Each east term then
belongs to the next core and each west term to the current one.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows.System

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
  (D : w.System u mesh)

open Collar

variable (σ : w.Choice) (ω : Sample)

def west (k : ℤ) : Op b.volume :=
  if hk : k ∈ b.cells ∧ k < b.n then
    embed ((w.cut k (σ k)).west_sub.trans (w.cut_volume k hk.1 (σ k))) ((D.red k (σ k)).L.op ω)
  else 0

def east (k : ℤ) : Op b.volume :=
  if hk : k ∈ b.cells ∧ k < b.n then
    embed ((w.cut k (σ k)).east_sub.trans (w.cut_volume k hk.1 (σ k))) ((D.red k (σ k)).R.op ω)
  else 0

lemma cut_action (k : ℤ) (hk : k ∈ b.cells) (hg : D.good σ k ω) :
    ∃ U : Op b.volume, U ∈ unitary (Op b.volume) ∧ Commute U (totalUp b.volume) ∧
      Supported (w.cutSites σ k) U ∧
      coords U (w.cutTerm σ (u^4096) ω k) =
        longitudinal b.volume ω (w.cutSites σ k) + D.west σ ω k + D.east σ ω k +
          D.remainder σ k ω := by
  by_cases h : k < b.n
  · have hd := w.active_domain k hk (σ (k-1)) (σ k) D.hu D.hB (hg hk).1
    obtain ⟨V,hu,hc,hv⟩ := (D.red k (σ k)).exact ω (hd.2.2 h)
    let c := w.cut k (σ k)
    let hsub := w.cut_volume k hk (σ k)
    refine ⟨embed (c.sites_sub.trans hsub) V,unitary_embed _ hu,embed_total _ hc,
      by rw [cutSites,ite_eq_left h]; exact embed_supported _ _,?_⟩
    rw [w.cutTerm_eq σ _ ω k hk h,← embed_trans c.sites_sub hsub,coords_embed,hv]
    have he : k ∈ b.cells ∧ k < b.n := ⟨hk,h⟩
    simp only [map_add,Cut.longitudinal,embed_trans,cutSites,ite_eq_left h,
      west,east,remainder,dite_eq_left he]
    rw [embed_energy]
  · refine ⟨1,one_mem _,Commute.one_left _,Supported.one _,?_⟩
    simp [cutTerm,cutSites,strip,h,west,east,remainder,exchanges,edges,coords]

structure CutBasis where
  gates : Layer b.cells b.volume
  support : ∀ k ∈ b.cells, Supported (w.cutSites σ k) (gates.op k)
  change : ∀ k ∈ b.cells,
      coords (gates.op k) (w.cutTerm σ (u^4096) ω k) =
        longitudinal b.volume ω (w.cutSites σ k) + D.west σ ω k + D.east σ ω k +
          D.remainder σ k ω

lemma cutSites_sub (k : ℤ) : w.cutSites σ k ⊆ (w.cut k (σ k)).sites := by
  rw [cutSites]
  split <;> simp

theorem exists_cutBasis (hg : ∀ k ∈ b.cells, D.good σ k ω) :
    Nonempty (D.CutBasis σ ω) := by
  choose! U hu hc hs he using fun k hk => D.cut_action σ ω k hk (hg k hk)
  refine ⟨⟨⟨U,hu,hc,?_⟩,hs,he⟩⟩
  intro k hk l hl hne
  refine ((hs k hk).mono (cutSites_sub σ k)).commute ((hs l hl).mono (cutSites_sub σ l)) (disjoint_left.mpr fun z hz hz' => ?_)
  have h₁ := b.mem_span.mp (w.cut_strip _ hk _ ((w.cut k (σ k)).sites_sub hz))
  have h₂ := b.mem_span.mp (w.cut_strip _ hl _ ((w.cut l (σ l)).sites_sub hz'))
  omega

lemma coreTerm_eq (k : ℤ) (hk : k ∈ b.cells) :
    D.coreTerm σ ω k =
      longitudinal b.volume ω (w.interior σ k) +
        (D.east σ ω (k-1) + D.west σ ω k + (u^4096)⁻¹ • exchanges b.volume (w.free σ k)) := by
  rw [coreTerm,dite_eq_left hk,w.coreMatrix_eq,embed_energy,embed_bonds,east,west]
  have hn := b.mem_cells.mp hk
  by_cases hl : 1 < k
  · have hp : k-1 ∈ b.cells ∧ k-1 < b.n := ⟨b.mem_cells.mpr ⟨by omega,by omega⟩,by omega⟩
    rw [dite_eq_left hl,dite_eq_left hp]
    by_cases h : k < b.n
    · rw [dite_eq_left h,dite_eq_left (And.intro hk h)]
    · rw [dite_eq_right h,dite_eq_right (fun hh => h hh.2)]
  · have hp : ¬ (k-1 ∈ b.cells ∧ k-1 < b.n) := fun hh =>
      hl (by have := b.mem_cells.mp hh.1; omega)
    rw [dite_eq_right hl,dite_eq_right hp]
    by_cases h : k < b.n
    · rw [dite_eq_left h,dite_eq_left (And.intro hk h)]
    · rw [dite_eq_right h,dite_eq_right (fun hh => h hh.2)]

lemma shift_east :
    ∑ k ∈ b.cells, D.east σ ω k = ∑ k ∈ b.cells, D.east σ ω (k-1) := by
  have h₀ : D.east σ ω 0 = 0 := by simp [east]
  have hn : D.east σ ω b.n = 0 := by simp [east]
  let f := D.east σ ω
  have hm : (∑ k ∈ b.cells, f k) = ∑ k ∈ Ico (1 : ℤ) b.n, f k := by
    symm
    refine sum_subset (fun k hk => b.mem_cells.mpr ⟨(mem_Ico.mp hk).1,(mem_Ico.mp hk).2.le⟩)
      (fun k hk he => ?_)
    have h := b.mem_cells.mp hk
    rw [show k = b.n by simp only [mem_Ico] at he; omega]
    exact hn
  have hp : (∑ k ∈ b.cells, f (k-1)) = ∑ k ∈ Ioc (1:ℤ) b.n, f (k-1) := by
    symm
    refine sum_subset (fun k hk => b.mem_cells.mpr ⟨(mem_Ioc.mp hk).1.le,(mem_Ioc.mp hk).2⟩)
      (fun k hk he => ?_)
    have h := b.mem_cells.mp hk
    rw [show k-1 = 0 by simp only [mem_Ioc] at he; omega]
    exact h₀
  refine hm.trans (Eq.trans ?_ hp.symm)
  refine sum_bij (fun k _ => k+1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Ioc,mem_Ico] at hk ⊢
    omega
  · intro k _ l _ he
    omega
  · intro k hk
    simp only [mem_Ioc,mem_Ico] at hk ⊢
    exact ⟨k-1,⟨by omega,by omega⟩,by omega⟩
  · intro k _
    rw [add_sub_cancel_right]

namespace CutBasis

variable {D σ ω} (C : D.CutBasis σ ω)

lemma free_fixed (k : ℤ) (hk : k ∈ b.cells) :
    coords C.gates.product (w.freeTerm σ (u^4096) ω k) = w.freeTerm σ (u^4096) ω k := by
  apply Layer.fixed
  intro l hl
  apply (C.support l hl).commute (w.freeTerm_support _ _ _ _)
  rw [cutSites]
  split
  next h => exact w.cut_free σ hl hk h
  next => exact disjoint_empty_left _

lemma rotate (k : ℤ) (hk : k ∈ b.cells) :
    coords C.gates.product (w.cutTerm σ (u^4096) ω k) =
      longitudinal b.volume ω (w.cutSites σ k) + D.west σ ω k + D.east σ ω k +
        D.remainder σ k ω := by
  rw [C.gates.single hk, C.change _ hk]
  intro l hl hne
  have hs : Supported (b.span l l) (C.gates.op l) :=
    (C.support l hl).mono ((cutSites_sub σ l).trans
      ((w.cut l _).sites_sub.trans (w.cut_strip l hl _)))
  apply hs.commute (w.cutTerm_support _ _ _ _ hk)
  apply disjoint_left.mpr
  intro z hz ht
  have h₁ := b.mem_span.mp hz
  have h₂ := b.mem_span.mp ht
  omega

lemma transform :
    coords C.gates.product ((u^4096)⁻¹ • H b.volume (u^4096) ω) = D.after σ ω := by
  have hu : 0 < u := by linarith [D.hu]
  rw [w.before σ _ ω (by positivity),coords_sum,after]
  have hsum : (∑ k ∈ b.cells, coords C.gates.product
      (w.freeTerm σ (u^4096) ω k + w.cutTerm σ (u^4096) ω k)) =
      ∑ k ∈ b.cells, (w.freeTerm σ (u^4096) ω k +
        (longitudinal b.volume ω (w.cutSites σ k) + D.west σ ω k + D.east σ ω k +
          D.remainder σ k ω)) := by
    refine sum_congr rfl fun k hk => ?_
    rw [coords_add,C.free_fixed _ hk,C.rotate _ hk]
  have hcore : (∑ k ∈ b.cells, (D.coreTerm σ ω k +
        longitudinal b.volume ω (w.middle k (σ k)) + D.remainder σ k ω)) =
      ∑ k ∈ b.cells, (longitudinal b.volume ω (w.interior σ k) +
        (D.east σ ω (k-1) + D.west σ ω k + (u^4096)⁻¹ • exchanges b.volume (w.free σ k)) +
          longitudinal b.volume ω (w.middle k (σ k)) + D.remainder σ k ω) := by
    refine sum_congr rfl fun k hk => ?_
    rw [D.coreTerm_eq σ ω k hk]
  rw [hsum,hcore]
  have hd := w.redistribute σ (u^4096) ω
  simp only [sum_add_distrib] at hd ⊢
  rw [D.shift_east σ ω,← add_assoc,← add_assoc,← add_assoc,hd]
  abel

end CutBasis
end Mbl.Heisenberg.Rotation.Windows.System
