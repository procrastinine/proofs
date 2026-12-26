import Kpz.Fluctuation.Noise
import Kpz.Fluctuation.Concatenate

/-!
# A formula for the prediction in terms of physical spins

The coefficients at the beginning of the interval multiply only
linear, geometrically weighted sums of the spins on the new sites.
This makes it possible to approximate the prediction using a
finite collection of block measurements.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

variable {k n : ℕ} {ε : ℝ}

def noise (F : Colours α d) (ε t : ℝ) (i j : Fin d) :=
  increment (predict F ε t) i j

omit [Nonempty α] in
lemma noise_centered (F : Colours α d) (ε t : ℝ) (i j : Fin d) :
    ptrS (noise F ε t i j) = 0 := residual_zero _

omit [Nonempty α] in
lemma predictBlock_next (F : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (he : 0 < ε) (t : ℝ) (n : ℕ) (i j : Fin d) :
    predictBlock F c z ε t (n+1) i j =
      xE α 1 (relax z • predictBlock F c z ε t n i j +
        (1-relax z) • (c i j • 1)) + z • thA (Fin.last n) (noise F ε t i j) := by
  rw [predictBlock,appendSite,placed,AlgEquiv.coe_toAlgHom,advance,map_add,map_smul,
    attach_old,old,increment_placed _ (fun _ => conjTranspose_auxHom _) _ he,attach_new]
  rw [show 1-relax z = ((‖z‖^2:ℝ):ℂ) by rw [relax,Complex.ofReal_sub,
    Complex.ofReal_one,sub_sub_cancel]]
  rfl

omit [Nonempty α] in
theorem predictBlock_formula (F : Colours α d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (he : 0 < ε) (t : ℝ) (n : ℕ) (i j : Fin d) :
    predictBlock F c z ε t n i j =
      auxHom α _ (relax z^n • F i j + (1-relax z^n) • (c i j • 1)) +
        drive (noise F ε t i j) n z := by
  induction n with
  | zero =>
    rw [predictBlock,old,placed,pow_zero,one_smul,sub_self,zero_smul,add_zero,drive_zero,add_zero]
  | succ n ih =>
    rw [predictBlock_next _ _ _ he,ih,drive_succ _ (noise_centered _ _ _ _ _),pow_succ]
    simp only [map_add,map_smul,map_one,xE_aux]
    module

def suffix (k n : ℕ) (z : ℂ) (q : Mat (Fin d)) :=
  ∑ l : Fin n, (z * relax z^(n-1-l.val)) • loc (Fin.natAdd k l) q

omit [Nonempty α] in
lemma join_site (l : Fin n) (q : Mat (Fin d)) :
    joinSites α d k n (siteHom _ _ (loc l q)) =
      siteHom α _ (loc (Fin.natAdd k l) q) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [join_apply]
  simp only [siteHom_apply,kronecker_apply,Matrix.one_apply,Prod.mk.injEq,loc_apply]
  have h : y = Function.update x (Fin.natAdd k l) (y (Fin.natAdd k l)) ↔
      (fun i => x (Fin.castAdd n i)) = (fun i => y (Fin.castAdd n i)) ∧
      (fun j => y (Fin.natAdd k j)) =
        Function.update (fun j => x (Fin.natAdd k j)) l (y (Fin.natAdd k l)) := by
    constructor
    · intro h
      constructor
      · funext i
        simpa [show Fin.castAdd n i ≠ Fin.natAdd k l by intro h; have := congrArg Fin.val h; simp at this; omega]
          using (congrFun h (Fin.castAdd n i)).symm
      · funext j
        by_cases hj : j = l
        · subst j; simp
        simpa [hj] using congrFun h (Fin.natAdd k j)
    · rintro ⟨h₁,h₂⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [show Fin.castAdd n j ≠ Fin.natAdd k l by intro h; have := congrArg Fin.val h; simp at this; omega]
          using (congrFun h₁ j).symm
      · by_cases hj : j = l
        · subst j; simp
        simpa [hj] using congrFun h₂ j
  simp only [h,ite_and,ite_mul,one_mul,zero_mul]

omit [Nonempty α] in
lemma join_pulse (z : ℂ) (q : Mat (Fin d)) :
    joinSites α d k n (siteHom _ _ (pulse n z q)) =
      siteHom α _ (suffix k n z q) := by
  simp only [pulse,suffix,map_sum,map_smul,join_site]

def measured (F : Colours (Cfg d k) d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (ε t : ℝ) (n : ℕ) : Colours (Cfg d (k+n)) d := fun i j =>
  Finite.padR n (relax z^n • F i j + (1-relax z^n) • (c i j • 1)) +
  ∑ a, ∑ b, Finite.padR n (ent (noise F ε t i j) a b) * suffix k n z (spin a b)

omit [Nonempty α] [NeZero d] in
lemma noise_site (F : Colours (Cfg d k) d) (he : 0 < ε) (t : ℝ) (i j a b : Fin d) :
    ent (noise (placed (siteHom α (Cfg d k)) F) ε t i j) a b =
      siteHom α _ (ent (noise F ε t i j) a b) := by
  rw [noise,increment_placed _ (fun _ => conjTranspose_siteHom _) _ he]
  rfl

omit [Nonempty α] in
lemma measured_join (F : Colours (Cfg d k) d) (c : Fin d → Fin d → ℂ) (z : ℂ)
    (he : 0 < ε) (t : ℝ) (n : ℕ) :
    placed (joinSites α d k n).toAlgHom (predictBlock (placed (siteHom α _) F) c z ε t n) =
      placed (siteHom α _) (measured F c z ε t n) := by
  funext i j
  rw [placed,AlgEquiv.coe_toAlgHom,predictBlock_formula _ _ _ he,map_add,join_aux,drive]
  simp only [map_sum,map_mul,join_aux,join_pulse,noise_site _ he,xE_site]
  simp only [placed,measured,map_add,map_smul,map_one,xE_site,map_sum,map_mul]

theorem measured_gain {G : Gate α d} {X : Colours α d} {z : ℂ} {e : ℝ}
    (h : Carries G X z) {F : Colours (Cfg d k) d}
    (hF : separation (entries (past G k)) (placed (siteHom α _) F) ≤ d*e)
    (he : 0 ≤ e) (he' : e ≤ 1) (hp : 0 < ε) (hu : ε ≤ d * e^2 / 16)
    (hn : n * ‖z‖^2 ≤ e^2 / 100) :
    separation (entries (past G (k+n))) (placed (siteHom α _)
      (measured F (means G) z ε (d*(1-e)) n)) ≤ d * (e - n * ‖z‖^2 * e^2 / 2) := by
  have hh := block_gain (h.place _ (sweepHom_adj G k)) hF he he' hp hu n hn
  rw [← past_join,← measured_join _ _ _ hp,separation_placed _ (fun _ => rfl)]
  rw [blockError,show spectatorGate (sweepHom G k) (sweepHom_adj G k) G = past G k from rfl,
    means_past] at hh
  exact hh


end Kpz.Fluctuation
