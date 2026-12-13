module

public import Kpz.Profile.WavePhaseDifferential

/-!
# Difference quotients of mixed phase products

The two coefficients of the physical row variation act on all the
letters of an ordered product. The Leibniz rule needs only convergence
of the individual difference quotients. After symmetrizing, the two
coefficients are the observables of the two enlarged sets.
-/

@[expose] public section

noncomputable section

open Filter
open scoped ComplexConjugate Topology

namespace Kpz.Profile.PhaseWord

variable {ι α : Type*} (z : ι → ℂ)

section Additive
variable {E : Type*} [Ring E] [Algebra ℂ E] (R S T : ι → E)

lemma direction_add (l : List ι) :
    direction z R (S+T) l = direction z R S l + direction z R T l := by
  have he : leibniz R (S+T) l = leibniz R S l + leibniz R T l := by
    induction l with
    | nil => simp [leibniz]
    | cons v l ih =>
      simp only [leibniz,Pi.add_apply,ih,add_mul,mul_add]
      abel
  rw [direction,direction,direction,he,smul_add]

lemma symmDirection_add (l : List ι) :
    symmDirection z R (S+T) l = symmDirection z R S l + symmDirection z R T l := by
  rw [symmDirection,symmDirection,symmDirection,← List.sum_map_add]
  congr 1
  exact List.map_congr_left fun a _ => direction_add z R S T a

end Additive

variable {F : Type*} [NormedRing F] [NormedAlgebra ℂ F]
  {l : Filter α} {s : α → ℂ} {X : α → ι → F} {R S : ι → F}

lemma product_limit (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ a in l, s a ≠ 0)
    {u : List ι}
    (hx : ∀ v ∈ u, Tendsto (fun a => (s a)⁻¹ • (X a v - R v)) l (𝓝 (S v))) :
    Tendsto (fun a => (s a)⁻¹ • ((u.map (X a)).prod - (u.map R).prod))
      l (𝓝 (leibniz R S u)) := by
  induction u with
  | nil => simp [leibniz,tendsto_const_nhds]
  | cons v u ih =>
    have hv := hx v (by simp)
    have hx' : Tendsto (fun a => X a v) l (𝓝 (R v)) := by
      have ht := (hs.smul hv).add_const (R v)
      rw [zero_smul,zero_add] at ht
      refine ht.congr' ?_
      filter_upwards [hs'] with a ha
      rw [smul_smul,mul_inv_cancel₀ ha,one_smul,sub_add_cancel]
    have hu := ih (fun w hw => hx w (List.mem_cons_of_mem _ hw))
    refine ((hv.mul_const (u.map R).prod).add (hx'.mul hu)).congr'
      (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [smul_mul_assoc,mul_smul_comm,← smul_add,List.map_cons,List.map_cons,
      List.prod_cons,List.prod_cons,sub_mul,mul_sub]
    congr 1
    abel

theorem symm_limit (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ a in l, s a ≠ 0)
    {u : List ι}
    (hx : ∀ v ∈ u, Tendsto (fun a => (s a)⁻¹ • (X a v - R v)) l (𝓝 (S v))) :
    Tendsto (fun a => (s a)⁻¹ • (symm z (X a) u - symm z R u))
      l (𝓝 (symmDirection z R S u)) := by
  have hb : ∀ v : List ι, v.Perm u →
      Tendsto (fun a => (s a)⁻¹ • (B z (X a) v - B z R v)) l (𝓝 (direction z R S v)) := by
    intro v hv
    have hp := product_limit hs hs' (u := v) (fun w hw => hx w (hv.mem_iff.mp hw))
    refine (hp.const_smul (denominator z v)⁻¹).congr' (Eventually.of_forall fun a => ?_)
    dsimp only
    rw [B,B,← smul_sub,smul_comm]
  have hh : ∀ L : List (List ι), (∀ v ∈ L, v.Perm u) →
      Tendsto (fun a => (s a)⁻¹ • ((L.map (B z (X a))).sum - (L.map (B z R)).sum))
        l (𝓝 (L.map (direction z R S)).sum) := by
    intro L
    induction L with
    | nil => simp [tendsto_const_nhds]
    | cons v L ih =>
      intro hp
      refine ((hb v (hp v (by simp))).add (ih (fun w hw =>
        hp w (List.mem_cons_of_mem _ hw)))).congr' (Eventually.of_forall fun a => ?_)
      dsimp only
      rw [← smul_add,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      congr 1
      abel
  exact hh _ fun _ hu => List.mem_permutations'.mp hu

theorem observable_limit [DecidableEq ι] (hs : Tendsto s l (𝓝 0)) (hs' : ∀ᶠ a in l, s a ≠ 0)
    {A : Finset ι} {w u : ι} (ha : A.Nonempty) (hw : w ∉ A) (hu : u ∉ A)
    (hzw : Set.InjOn z (↑(insert w A) : Set ι))
    (hzu : Set.InjOn z (↑(insert u A) : Set ι))
    (L : F →L[ℂ] ℂ) (h k : ℂ)
    (hx : ∀ v ∈ A, Tendsto (fun a => (s a)⁻¹ • (X a v - R v)) l
      (𝓝 (h • insertion (z w) (z v) (R w) (R v) + k • insertion (z u) (z v) (R u) (R v)))) :
    Tendsto (fun a => (s a)⁻¹ * (observable z L (X a) A - observable z L R A)) l
      (𝓝 (h * observable z L R (insert w A) + k * observable z L R (insert u A))) := by
  let S := (h*Complex.I) • letter z R w + (k*Complex.I) • letter z R u
  have ht : ∀ v ∈ A.toList, Tendsto (fun a => (s a)⁻¹ • (X a v - R v)) l (𝓝 (S v)) := by
    intro v hv
    simpa only [S,Pi.add_apply,Pi.smul_apply,insertion,letter,smul_smul,mul_assoc] using
      hx v (Finset.mem_toList.mp hv)
  have hd := symm_limit z hs hs' ht
  unfold S at hd
  rw [symmDirection_add,symmDirection_smul,symmDirection_smul,
    total_insert z R ha hw hzw,total_insert z R ha hu hzu] at hd
  have he := (L.continuous.continuousAt.tendsto.comp hd).const_mul (Complex.I^(A.card-1))
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  have hg : Complex.I^(A.card-1)*Complex.I = Complex.I^A.card := by
    rw [← pow_succ,Nat.sub_add_cancel (Finset.card_pos.mpr ha)]
  simp only [observable,Finset.card_insert_of_notMem hw,Finset.card_insert_of_notMem hu,
    Nat.add_sub_cancel]
  rw [← hg]
  convert he using 2
  · rw [Function.comp_apply,map_smul,map_sub,smul_eq_mul,total,total]
    ring
  · ring

def moved (R : ι → F) (w h : ℂ) (t : ℝ) (c : ℂ) (E Q : F) (v : ι) : F :=
  conjugate (conjugator w (point w h t) c (z v) E Q) (R v)

/-- The full mixed product has the prescribed first variation along every
converging family of lines. The assumptions on the coordinates allow all
mixtures of upper and lower half-plane points in the original set. -/
theorem moved_limit [DecidableEq ι] [CompleteSpace F] {A : Finset ι} {w u : ι}
    (ha : A.Nonempty) (hw : w ∉ A) (hu : u ∉ A)
    (hzw : Set.InjOn z (↑(insert w A) : Set ι))
    (hzu : Set.InjOn z (↑(insert u A) : Set ι))
    (hwu : z u = conj (z w)) (hn : z w ≠ conj (z w))
    {t : α → ℝ} {E : α → F} {m : α → ℂ} {P Q : F} {c : ℂ}
    (ht : Tendsto t l (𝓝 0)) (ht' : ∀ᶠ a in l, t a ≠ 0)
    (hm : Tendsto m l (𝓝 c)) (he : Tendsto E l (𝓝 P))
    (he' : ∀ᶠ a in l, E a * E a = E a ∧ E a * Q * E a = m a • E a)
    (hc : c ≠ 0) (hrw : R w = oblique c P Q) (hru : R u = -oblique c Q P)
    (L : F →L[ℂ] ℂ) (h : ℂ) :
    Tendsto (fun a => (Complex.I * (t a : ℂ))⁻¹ *
      (observable z L (moved z R (z w) h (t a) (m a) (E a) Q) A - observable z L R A)) l
      (𝓝 (h * observable z L R (insert w A) + conj h * observable z L R (insert u A))) := by
  have hs : Tendsto (fun a => Complex.I * (t a : ℂ)) l (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul Complex.I
  refine observable_limit z hs (ht'.mono fun a h' =>
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr h')) ha hw hu hzw hzu L h (conj h) ?_
  intro v hv
  have hvw : z v ≠ z w := by
    intro eq
    have heq := hzw (Finset.mem_insert_of_mem hv) (Finset.mem_insert_self ..) eq
    exact hw (heq ▸ hv)
  have hvu : z v ≠ conj (z w) := by
    rw [← hwu]
    intro eq
    have heq := hzu (Finset.mem_insert_of_mem hv) (Finset.mem_insert_self ..) eq
    exact hu (heq ▸ hv)
  rw [hrw,hru,hwu]
  exact insertion_limit ht ht' hm he he' hn hc hvw hvu h _

end Kpz.Profile.PhaseWord
