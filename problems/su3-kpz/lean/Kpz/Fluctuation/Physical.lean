import Kpz.Fluctuation.ReachNoise
import Kpz.Fluctuation.Dyadic

/-!
# Closing the block prediction in physical observables

The update depends on the previous measurement, on deterministic
coefficients that have limits, and on linear spin sums supported on
the new sites. Each part admits a finite approximation.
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

abbrev Physical (d : ℕ) (L : ℕ → ℕ) := (N : ℕ) → Colours (Cfg d (L N)) d

def FiniteTest (F : Physical d L) : Prop := ∀ i j, Basic (fun N => F N i j)

def Accessible (F : Physical d L) : Prop := ∀ i j, Reach (fun N => F N i j)

def Settles (c : ℕ → Fin d → Fin d → ℂ) :=
  ∀ i j, ∃ v, Tendsto (fun N => c N i j) atTop (𝓝 v)

variable {z : ℕ → ℂ} {ξ : ℂ} {F : Physical d L} {c : ℕ → Fin d → Fin d → ℂ}

theorem FiniteTest.update (h : FiniteTest F) (hL : Sized L) (hR : Sized R)
    (hz : Weak z ξ) (hc : Settles c) {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    Accessible (L:=fun N => L N + R N) (fun N => measured (F N) (c N) (z N) ε t (R N)) := by
  intro i j
  obtain ⟨b,hb⟩ := hR
  obtain ⟨v,hv⟩ := hc i j
  have hp := hz.powers hb
  have hd := (((h i j).reach.smul_limit hp).add
    ((reach_one.smul_limit hv).smul_limit ((tendsto_const_nhds (x:=(1:ℂ))).sub hp))).pad R
  refine hd.add (reach_sum univ fun a _ => reach_sum univ fun b _ => ?_)
  have hk := (readable_noise (F:=F) h he t i j a b).pad R
  exact hk.reach.mul (reach_suffix hz (spin_centered a b) hL ⟨_,hb⟩) hk.bound

lemma Accessible.approximate (h : Accessible F) {u : ℝ} (hu : 0 < u) :
    ∃ A : Physical d L, FiniteTest A ∧ ∀ᶠ N in atTop, separation (F N) (A N) ≤ u := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  let r := Real.sqrt (u / d^2)
  have hr : 0 < r := by unfold r; positivity
  choose B hB hε using fun i j => h i j r hr
  refine ⟨fun N i j => B i j N,fun i j => hB i j,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hε i)] with N hN
  refine (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    show ms (F N i j - B i j N) ≤ r^2 from ?_).trans ?_
  · rw [ms_nrmA]
    exact pow_le_pow_left₀ (size_nonneg _) (hN i j).le _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,r,Real.sq_sqrt (by positivity : 0 ≤ u / d^2)]
  exact le_of_eq (by field_simp)

omit [Nonempty α] [NeZero d] in
lemma separation_split (X Y Z : Colours α d) (t : ℝ) :
    t * separation X Z ≤ (1+t)*(t*separation X Y + separation Y Z) := by
  have h (A B : Mat α) :
      t * ms (A+B) ≤ (1+t)*(t*ms A+ms B) := by
    have h₁ := ms_nonneg ((t:ℂ) • A - B)
    rw [ms_sub,ms_scale,Complex.norm_real,Real.norm_eq_abs,sq_abs,conjTranspose_smul,
      Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,ntr_smul,Complex.re_ofReal_mul] at h₁
    rw [ms_add]
    linarith
  simp only [separation,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simpa only [sub_add_sub_cancel] using h (X i j-Y i j) (Y i j-Z i j)

omit [Nonempty α] [NeZero d] in
lemma replace_prediction {X Y Z : Colours α d} {e u : ℝ} (hu : 0 < u)
    (he : separation X Y ≤ e) (he' : e ≤ d) (hu' : u ≤ 1)
    (hz : separation Y Z ≤ u^2) :
    separation X Z ≤ e + u*(d+2) := by
  apply le_of_mul_le_mul_left _ hu
  apply (separation_split X Y Z u).trans
  have hv := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he hu.le) hz)
    (show 0 ≤ 1+u by positivity)
  linarith only [hv,mul_le_mul_of_nonneg_left he' (sq_nonneg u),
    mul_le_of_le_one_right (sq_nonneg u) hu']

end Kpz.Fluctuation
