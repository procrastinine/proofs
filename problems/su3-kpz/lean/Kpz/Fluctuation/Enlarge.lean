import Kpz.Fluctuation.ExpApprox
import Kpz.Fluctuation.Realization

/-!
# Approximations on intervals containing a prescribed interval

A comparison with a transformed local observable can always be made
in a window containing its original support. The inclusion preserves
products and adjoints and does not increase the operator norm.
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

variable {a b c : ℕ → ℤ} {X : ℕ → Hs d}

structure Enlargement (b : ℕ → ℤ) (L : ℕ → ℕ) (a : ℕ → ℤ) (R : ℕ → ℕ) where
  offset : ℕ → ℕ
  aligned : ∀ N, a N + offset N = b N
  fits : ∀ N, offset N + L N ≤ R N
  bounded : Sized offset

namespace Enlargement

variable (p : Enlargement b L a R)

def atScale (N : ℕ) : ChainOp d (L N) →⋆ₐ[ℂ] ChainOp d (R N) :=
  padStar (p.fits N) (a N)

lemma place (N : ℕ) (Y : ChainOp d (L N)) :
    emb (a N) (R N) (p.atScale N Y) = emb (b N) (L N) Y := by
  rw [atScale,padStar_apply,emb_padL (p.fits N),p.aligned]

lemma bound (N : ℕ) (Y : ChainOp d (L N)) : ‖p.atScale N Y‖ ≤ ‖Y‖ :=
  NonUnitalStarAlgHom.norm_apply_le (p.atScale N) Y

lemma basic {F : Window d L} (h : Basic F) :
    Basic (fun N => p.atScale N (F N)) :=
  h.include_window _ p.fits p.bounded

lemma adj (N : ℕ) (Y : ChainOp d (L N)) :
    p.atScale N Yᴴ = (p.atScale N Y)ᴴ := map_star _ _

lemma hermitian (N : ℕ) {Y : ChainOp d (L N)} (h : Yᴴ = Y) :
    (p.atScale N Y)ᴴ = p.atScale N Y := by rw [← p.adj,h]

end Enlargement

lemma Strong.enlarge (h : Strong X) (hb : Located b) (hL : Sized L) {ε : ℝ} (he : 0 < ε) :
    ∃ (a : ℕ → ℤ) (R : ℕ → ℕ) (F : Window d R), Nonempty (Enlargement b L a R) ∧
      Located a ∧ Sized R ∧ Basic F ∧ ∀ᶠ N in atTop, ‖X N-emb (a N) (R N) (F N)‖ < ε := by
  obtain ⟨c,K,Y,hc,hK,hY,h₁⟩ := h ε he
  let a := fun N => min (b N) (c N)
  have ha : Located a := hb.minimum hc
  have h₁' (N : ℕ) : a N ≤ b N := min_le_left _ _
  have h₂' (N : ℕ) : a N ≤ c N := min_le_right _ _
  let R := fun N => ((b N-a N).toNat+L N)+((c N-a N).toNat+K N)
  have hR : Sized R := ((ha.offset hb h₁').add hL).add ((ha.offset hc h₂').add hK)
  obtain ⟨F,hF,hF'⟩ := expand_window (R:=R) hY ha hc h₂' (fun _ => Nat.le_add_left _ _)
  have hp : Enlargement b L a R :=
    ⟨_,fun N => by rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h₁' N)),add_sub_cancel],
      fun _ => Nat.le_add_right _ _,ha.offset hb h₁'⟩
  exact ⟨a,R,F,⟨hp⟩,ha,hR,hF,h₁.mono fun N hN => by rwa [hF']⟩

variable {U : ℕ → Hs d →L[ℂ] Hs d} {F Z : Window d L}
  (hU : ∀ N, Realized (U N)) (hb : Located b) (hL : Sized L)

include hU hb hL in
lemma strong_adjoint
    (h : Strong (fun N => U N (emb (b N) (L N) (F N)))) :
    Strong (fun N => U N (emb (b N) (L N) (F N)ᴴ)) := by
  intro ε hε
  obtain ⟨a,R,Y,⟨p⟩,ha,hR,hY,h₁⟩ := h.enlarge hb hL hε
  refine ⟨a,R,_,ha,hR,hY.adj,?_⟩
  filter_upwards [h₁] with N hN
  rw [← p.place, p.adj, (hU N).on_adj, p.place]
  exact hN

include hU hb hL in
lemma strong_product (hz : Basic Z)
    (h : Strong (fun N => U N (emb (b N) (L N) (F N))))
    (g : Strong (fun N => U N (emb (b N) (L N) (Z N)))) :
    Strong (fun N => U N (emb (b N) (L N) (F N * Z N))) := by
  intro ε hε
  obtain ⟨z,hz',hZ⟩ := hz.controlled
  obtain ⟨a,R,Y,⟨p⟩,ha,hR,hY,h₁⟩ := h.enlarge hb hL (show 0 < ε/2/z by positivity)
  obtain ⟨y,hy',hy⟩ := hY.controlled
  obtain ⟨c,K,B,⟨r⟩,hc,hK,hB,h₂⟩ := g.enlarge ha hR (show 0 < ε/2/y by positivity)
  refine ⟨c,K,_,hc,hK,(r.basic hY).mul hB,?_⟩
  filter_upwards [h₁,h₂,hZ,hy] with N hN hN' hZ' hyN
  rw [← p.place,← r.place,map_mul,map_mul]
  refine ((hU N).on_mul _ _ _ _ _).trans_lt ?_
  rw [r.place,p.place,r.place,r.place,p.place]
  exact (add_lt_add
    ((mul_le_mul_of_nonneg_right ((r.bound N _).trans ((p.bound N _).trans hZ'))
      (norm_nonneg _)).trans_lt ((lt_div_iff₀' hz').mp hN))
    ((mul_le_mul_of_nonneg_right ((r.bound N _).trans hyN)
      (norm_nonneg _)).trans_lt ((lt_div_iff₀' hy').mp hN'))).trans_eq (add_halves _)

end Kpz.Fluctuation
