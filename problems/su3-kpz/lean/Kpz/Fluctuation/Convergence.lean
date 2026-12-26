import Kpz.Fluctuation.CutDistance

/-!
# Strong convergence of fluctuations

A sequence of tracial vectors has a strong limit if, for each
accuracy, it can be approximated in norm by the same finite expression
in spin exponentials at all sufficiently large scales. Both endpoints
of the measurement window must have limits on the spatial scale.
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

variable {A : ℕ → Type} [∀ N, Fintype (A N)] [∀ N, DecidableEq (A N)] [∀ N, Nonempty (A N)]
  {G : ∀ N, Gate (A N) d} {z : ℕ → ℂ} {ξ : ℂ}
  {P : ∀ N, Colours (A N) d}

def position (b : ℕ → ℤ) (N : ℕ) := (b N:ℝ) / (N:ℝ)^2

def Located (b : ℕ → ℤ) : Prop := ∃ x, Tendsto (position b) atTop (𝓝 x)

def Strong (X : ℕ → Hs d) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ → ℤ) (L : ℕ → ℕ) (F : Window d L),
    Located b ∧ Sized L ∧ Basic F ∧ ∀ᶠ N in atTop, ‖X N - emb (b N) (L N) (F N)‖ < ε

variable {b c : ℕ → ℤ} {X Y : ℕ → Hs d}

lemma located_const (x : ℤ) : Located (fun _ => x) := by
  have h := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.pow 2).const_mul (x:ℝ)
  simp only [Pi.inv_apply,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  exact ⟨0,h.congr fun N => by rw [position,div_eq_mul_inv,inv_pow]⟩

lemma Located.add (hb : Located b) (hc : Located c) : Located (fun N => b N + c N) := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨y,hy⟩ := hc
  exact ⟨x+y,(hx.add hy).congr fun N => by rw [position,position,position,Int.cast_add,add_div]⟩

lemma Located.sub (hb : Located b) (hc : Located c) : Located (fun N => b N - c N) := by
  obtain ⟨x,hx⟩ := hb
  obtain ⟨y,hy⟩ := hc
  exact ⟨x-y,(hx.sub hy).congr fun N => by rw [position,position,position,Int.cast_sub,sub_div]⟩

lemma Sized.located (h : Sized L) : Located (fun N => (L N:ℤ)) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx.congr fun N => by rw [position,scale,Int.cast_natCast]⟩

lemma Strong.close (h : ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ → Hs d, Strong Y ∧
    ∀ᶠ N in atTop, ‖X N-Y N‖ < ε) : Strong X := by
  intro ε hε
  obtain ⟨Y,hy,hY⟩ := h (ε/2) (half_pos hε)
  obtain ⟨b,L,F,hb,hL,hF,h₁⟩ := hy (ε/2) (half_pos hε)
  exact ⟨b,L,F,hb,hL,hF,(hY.and h₁).mono fun N hN =>
    (norm_sub_le_norm_sub_add_norm_sub _ (Y N) _).trans_lt
      ((add_lt_add hN.1 hN.2).trans_eq (add_halves _))⟩

lemma Strong.congr (h : Strong X) (he : ∀ᶠ N in atTop, X N = Y N) : Strong Y := by
  intro ε hε
  obtain ⟨b,L,F,hb,hL,hF,h₁⟩ := h ε hε
  exact ⟨b,L,F,hb,hL,hF,(he.and h₁).mono fun N h => h.1 ▸ h.2⟩

lemma Reach.strong {F : Window d L} (h : Reach F) (hb : Located b) (hL : Sized L) :
    Strong (fun N => emb (b N) (L N) (F N)) := by
  intro ε hε
  obtain ⟨Z,hz,h₁⟩ := h ε hε
  refine ⟨b,L,Z,hb,hL,hz,h₁.mono fun N hN => ?_⟩
  rwa [← emb_sub,norm_emb]

theorem strong_entry (hz : Weak z ξ) (hc : Settles (fun N => means (G N)))
    (hG : ∀ᶠ N in atTop, Carries (G N) (P N) (z N))
    (hb : Located b) (i j : Fin d) :
    Strong (fun N => (G N).bn (entries (G N) i j) (b N)) := by
  intro ε hε
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  obtain ⟨L,hL,F,hF,h₁⟩ := recover_gate hz hc hG (show 0 < ε^2/2/d by positivity)
  refine ⟨_,L,_,(hb.add (located_const 1)).sub hL.located,hL,hF i j,?_⟩
  filter_upwards [h₁] with N hN
  have h₂ := (cut_entry (G N) (b N) (F N) i j).trans hN
  rw [mul_div_cancel₀ _ hd.ne'] at h₂
  exact lt_of_not_ge fun he => (h₂.trans_lt (half_lt_self (sq_pos_of_pos hε))).not_ge
    (pow_le_pow_left₀ hε.le he _)

end Kpz.Fluctuation
