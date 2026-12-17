import Kpz.ThermalCurrent.VertexPowerLevi
import Kpz.ThermalCurrent.VertexPowerFamily

/-!
# The three products with a large spin

For a fixed physical spin the labels come from a bounded list
of Levi highest weights. Two powers on the same ray and a power
paired with its dual use the orthogonal root coordinates instead.
In each case the eigenvalues follow from the joint highest weights.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace PowerPair

variable {I J : Type} [Fintype I] [Fintype J] {K : ℕ}
    {R : RootBasis V I J} {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

open PairSpectrum

variable {B : Rep G α} {F : Type} [Fintype F] {wt : F → I → ℝ}
    {P : PairSpectrum V B F} {H : I → Mat α} {E : J → Mat α} {ρ : I → ℝ}

open Kpz.ThermalRegister

variable [Nonempty J] [NeZero d] {s t m : ℕ} {ω : I → ℝ}
    {T : Type} [Fintype T] {Γ : LongRoots T I}

omit [Fintype T] in
theorem fixed [Nonempty α] {μ : T → I → ℝ} (h : RootFrame R ρ)
    (hx : R.HighestColumn ((s:ℝ) • ω) x) (D : P.HighestSectors R H E wt)
    (hl : ∀ η, 0 < Module.finrank ℂ (R.leviHighest H E ((s:ℝ) • ω) η) → ∃ i, η = μ i) :
    Nonempty (PowerSpectrum P s ω ρ μ ((N:ℝ)*B.cT)) := by
  obtain ⟨f,hf⟩ := labels h hx D hl
  refine ⟨f,fun j => ?_⟩
  rw [eigen h D,hf,h.casimir hx,sub_add_eq_sub_sub]

theorem site [NeZero n] {B : Rep G (Fin n)} {P : PairSpectrum V B F}
    {H : I → One n} {E : J → One n} {μ : Fin (m+1) → I → ℝ} {root : F}
    (h : RootFrame R ρ) (hx : R.HighestColumn ((s:ℝ) • ω) x)
    (D : P.HighestSectors R H E wt)
    (hl : ∀ η, 0 < Module.finrank ℂ (R.leviHighest H E ((s:ℝ) • ω) η) → ∃ i, η = μ i)
    (hs : ∀ η, Module.finrank ℂ (R.leviHighest H E ((s:ℝ) • ω) η) ≤ 1)
    (ht : wt root = (s:ℝ) • ω + μ 0)
    (hg : ∀ i, ω ⬝ᵥ (μ 0 - μ i) = (i.val : ℝ))
    (hw : ∀ k, |ω ⬝ᵥ R.rootWeight k| ≤ 1) :
    Nonempty (PowerSite P root s ω ρ μ) := by
  obtain ⟨f,hf⟩ := embedding h hx D hl hs
  refine ⟨f,?_,hg,(N:ℝ)*V.cT + N*B.cT,fun j => ?_,?_⟩
  · have hm := add_left_cancel ((hf root).symm.trans ht)
    have hh := hg (f root)
    rw [hm,sub_self,dotProduct_zero] at hh
    exact_mod_cast hh.symm
  · rw [eigen h D,hf]
  intro i j e
  obtain ⟨u,hu⟩ := h.chamber
  have he := D.selection h.positive.ne' hu e
  rw [hf,hf,add_sub_add_left_eq_sub] at he
  rcases he with he | ⟨k,he⟩ | ⟨k,he⟩
  · rw [he,dotProduct_zero,abs_zero]
    norm_num
  · rw [he]; exact hw k
  rw [he,dotProduct_neg,abs_neg]
  exact hw k

theorem exchange [Nonempty α] (h : RootFrame R ρ) (D : P.HighestSectors R H E wt)
    (hp : ∀ i, ω ⬝ᵥ Γ.γ i = 1) (hr : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i)
    (hn : Function.Injective wt)
    (hl : ∀ j, ∃ y : T → ℕ, (∀ i, y i ≤ min s t) ∧
      wt j = ((s:ℝ) + t) • ω - Γ.lower (fun i => y i)) :
    Nonempty (Cominuscule P s t T I) := by
  choose y hy hw using hl
  obtain ⟨u,hu⟩ := h.chamber
  refine ⟨{ roots := Γ, m := y, highest := wt, top := ((s:ℝ) + t) • ω, ρ := ρ
            offset := (N:ℝ)*V.cT + N*B.cT
            bounded := hy
            pairing := fun i => by rw [smul_dotProduct,hp,smul_eq_mul,mul_one]
            dominant := hr
            coordinates := hw
            distinct := hn
            casimir := eigen h D
            selection := fun _ _ e => D.length_bound h.positive.ne' hu h.short e }⟩

theorem dual {Sec : LaxData.Sectors V.T} {e : Fin (Sec.k+1) → ℝ}
    {hc : ∀ i X, V.cas (Sec.P i X) = (e i:ℂ) • Sec.P i X}
    {H : I → One d} {E : J → One d} {wt : Fin (Sec.k+1) → I → ℝ}
    (h : RootFrame R ρ) (D : (endSpectrum Sec e hc).HighestSectors R H E wt)
    (hn : Function.Injective wt)
    (hl : ∀ j, ∃ y : T → ℕ, (∀ i, y i ≤ s) ∧ wt j = Γ.lower (fun i => y i))
    (ht : wt 0 = 0) :
    Nonempty (PowerDual (A:=V) Sec s Γ ρ) := by
  choose y hy hw using hl
  obtain ⟨u,hu⟩ := h.chamber
  refine ⟨e,hc,{ m := y, highest := wt, offset := -((N:ℝ)*V.cT)
                 bounded := hy
                 coordinates := hw
                 distinct := hn
                 casimir := fun j => ?_
                 selection := fun _ _ e => D.length_bound h.positive.ne' hu h.short e },ht⟩
  rw [eigen h D,rootCasimir,show (contra V).cT = V.cT from rfl]
  ring

end PowerPair
end Kpz.ThermalCurrent
