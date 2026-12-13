import Gacs.BurstLaw

/-!
# Instability at the critical power

A single disturbance shaped like two crossing line segments seeds a growing
triangle. For cones of observation of successively doubled radii, a burst can
be placed at order the cube of the radius many points. The local cost for a
given update is paid only by the bursts on one time slice whose arms meet it.
-/

open Real Gacs.Toom

noncomputable section

namespace Gacs.Bursts.Cross

def arms (t r a b : ℕ) : Finset Pt :=
  ((Finset.range (3*r+1)).image fun i : ℕ => (t, (a:ℤ), (i:ℤ))) ∪
  ((Finset.range (3*r+1)).image fun i : ℕ => (t, (i:ℤ), (b:ℤ)))

theorem arms_size (t r a b : ℕ) (hr : 1 ≤ r) : (arms t r a b).card ≤ 8*r := by
  unfold arms
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
  rw [Finset.card_range]
  omega

theorem arms_point {t r a b : ℕ} {u : Pt} (hu : u ∈ arms t r a b) :
    u.1 = t ∧ (u.2.1.toNat = a ∨ u.2.2.toNat = b) := by
  rcases Finset.mem_union.mp hu with h|h <;>
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h <;> simp

/-- Persistence along the two arms, and filling the triangle behind them. -/
theorem triangle {t r a b : ℕ} {E : Set Pt} (he : ∀ v ∈ arms t r a b, v ∈ E)
    (k x y : ℕ) (hx : x+k ≤ 3*r) (hy : y+k ≤ 3*r)
    (h : x = a ∨ y = b ∨ (x ≤ a ∧ y ≤ b ∧ a+b ≤ x+y+k)) :
    lowHistory necStep E (t+1+k) ((x:ℤ), (y:ℤ)) = false := by
  induction k generalizing x y with
  | zero =>
    apply lowHistory_succ_of_mem
    apply he
    apply Finset.mem_union.mpr
    rcases (show x = a ∨ y = b by omega) with rfl|rfl
    · exact Or.inl (Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr (by omega), rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), rfl⟩)
  | succ k ih =>
    rw [Nat.add_succ]
    by_cases hf : (t+1+k, (x:ℤ), (y:ℤ)) ∈ E
    · exact lowHistory_succ_of_mem hf
    rw [lowHistory_succ_of_not_mem hf]
    simp only [necStep, maj]
    by_cases ha : x = a
    · have hc := ih x y (by omega) (by omega) (by omega)
      have hn := ih x (y+1) (by omega) (by omega) (by omega)
      push_cast at hn
      simp [hc, hn]
    by_cases hb : y = b
    · have hc := ih x y (by omega) (by omega) (by omega)
      have hw := ih (x+1) y (by omega) (by omega) (by omega)
      push_cast at hw
      simp [hc, hw]
    have hn := ih x (y+1) (by omega) (by omega) (by omega)
    have hw := ih (x+1) y (by omega) (by omega) (by omega)
    push_cast at hn hw
    simp [hn, hw]


/-- The three shifts in a layer choose the time and the two arms. -/
abbrev Index := ℕ × ℕ × ℕ × ℕ

def number (j s a b : ℕ) := Encodable.encode (j,s,a,b)

def decode : ℕ → Index := Function.invFun Encodable.encode

@[simp] theorem decode_number (j s a b : ℕ) :
    decode (number j s a b) = (j,s,a,b) :=
  Function.leftInverse_invFun Encodable.encode_injective _

def radius (j : ℕ) : ℕ := 2^j

theorem radius_pos (j : ℕ) : 1 ≤ radius j := Nat.one_le_pow _ _ (by decide)

def layer (j : ℕ) : Finset ℕ :=
  let R := Finset.range (radius j)
  (R ×ˢ R ×ˢ R).image fun z => number j z.1 z.2.1 z.2.2

theorem in_layer {i j : ℕ} (h : i ∈ layer j) :
    ∃ s < radius j, ∃ a < radius j, ∃ b < radius j, number j s a b = i := by
  obtain ⟨⟨s,a,b⟩,hz,rfl⟩ := Finset.mem_image.mp h
  simp only [Finset.mem_product, Finset.mem_range] at hz
  exact ⟨s,hz.1,a,hz.2.1,b,hz.2.2,rfl⟩

theorem layer_size (j : ℕ) : (layer j).card = (radius j)^3 := by
  unfold layer
  dsimp only
  rw [Finset.card_image_of_injective, Finset.card_product, Finset.card_product,
    Finset.card_range]
  · ring
  · rintro ⟨s,a,b⟩ ⟨s',a',b'⟩ h
    simpa using congrArg decode h

theorem disjoint_layers (J : ℕ) :
    (↑(Finset.range J) : Set ℕ).PairwiseDisjoint layer := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro k hk hg
  obtain ⟨s,_,a,_,b,_,rfl⟩ := in_layer hk
  obtain ⟨s',_,a',_,b',_,h⟩ := in_layer hg
  apply hij
  simpa using congrArg (fun n => (decode n).1) h.symm

def horizon (J : ℕ) : ℕ := 4*radius J

def slot (J j s : ℕ) : ℕ := horizon J - (2*radius j+s+1)

theorem slot_eq {J j s : ℕ} (hj : j < J) (hs : s < radius j) :
    slot J j s + 1 + (2*radius j+s) = horizon J := by
  have hr : radius j ≤ radius J := Nat.pow_le_pow_right (by decide) hj.le
  unfold slot horizon
  omega

theorem slot_lt {J i j t s : ℕ} (hi : i < j) (hj : j < J)
    (ht : t < radius i) (hs : s < radius j) :
    slot J j s < slot J i t := by
  have hr : 2*radius i ≤ radius j := by
    simpa [radius, pow_succ, mul_comm] using Nat.pow_le_pow_right (n := 2) (by decide) hi
  have h₁ := slot_eq (hi.trans hj) ht
  have h₂ := slot_eq hj hs
  omega

theorem slot_inj {J i j t s : ℕ} (hi : i < J) (hj : j < J)
    (ht : t < radius i) (hs : s < radius j) (h : slot J i t = slot J j s) :
    i = j ∧ t = s := by
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact ((slot_lt hl hj ht hs).ne h.symm).elim
  · have h₁ := slot_eq hi ht
    have h₂ := slot_eq hj hs
    omega
  · exact ((slot_lt hl hi hs ht).ne h).elim

def source (J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) : Source where
  G := (Finset.range J).biUnion layer
  sites i := let ⟨j,s,a,b⟩ := decode i
             arms (slot J j s) (radius j) a b
  cost i := θ / (128*(radius (decode i).1 : ℝ)^3)
  nonneg := fun _ => by positivity

variable {J : ℕ} {θ : ℝ} {hθ : 0 ≤ θ}

theorem index {i : ℕ} (h : i ∈ (source J θ hθ).G) :
    ∃ j < J, ∃ s < radius j, ∃ a < radius j, ∃ b < radius j, number j s a b = i := by
  obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp h
  exact ⟨j,Finset.mem_range.mp hj, in_layer hi⟩

theorem sites_eq (j s a b : ℕ) :
    (source J θ hθ).sites (number j s a b) = arms (slot J j s) (radius j) a b := by
  simp [source]

theorem cost_eq (j s a b : ℕ) :
    (source J θ hθ).cost (number j s a b) = θ/(128*(radius j:ℝ)^3) := by
  simp [source]


theorem total (J : ℕ) (θ : ℝ) (hθ : 0 ≤ θ) :
    (∑ i ∈ (source J θ hθ).G, (source J θ hθ).cost i) = J * (θ/128) := by
  change (∑ i ∈ (Finset.range J).biUnion layer, _) = _
  rw [Finset.sum_biUnion (disjoint_layers J)]
  have hh (j : ℕ) : (∑ i ∈ layer j, (source J θ hθ).cost i) = θ/128 := by
    have hr : 0 < (radius j:ℝ) := by exact_mod_cast (show 0 < radius j from radius_pos j)
    calc
      _ = ∑ _i ∈ layer j, θ/(128*(radius j:ℝ)^3) := by
        apply Finset.sum_congr rfl
        intro i hi
        obtain ⟨s,_,a,_,b,_,rfl⟩ := in_layer hi
        exact cost_eq j s a b
      _ = θ/128 := by
        rw [Finset.sum_const, nsmul_eq_mul, layer_size, Nat.cast_pow]
        field_simp
  simp [hh]

theorem small (h1 : θ ≤ 1) (i : ℕ) (_ : i ∈ (source J θ hθ).G) :
    (source J θ hθ).cost i ≤ 1 := by
  have hr : 1 ≤ (radius (decode i).1:ℝ) := by exact_mod_cast radius_pos _
  have hp := one_le_pow₀ hr (n := 3)
  change θ / (128*(radius (decode i).1:ℝ)^3) ≤ 1
  exact div_le_one_of_le₀ (by linarith) (by positivity)

def slice (j s : ℕ) (u : Pt) : Finset ℕ :=
  ((Finset.range (radius j)).image fun b => number j s u.2.1.toNat b) ∪
  ((Finset.range (radius j)).image fun a => number j s a u.2.2.toNat)

theorem slice_size (j s : ℕ) (u : Pt) : (slice j s u).card ≤ 2*radius j := by
  unfold slice
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans
  simp [two_mul]

theorem slice_cost {u : Pt} {j s i : ℕ} (h : i ∈ slice j s u) :
    (source J θ hθ).cost i = θ/(128*(radius j:ℝ)^3) := by
  rcases Finset.mem_union.mp h with h|h <;>
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h <;> exact cost_eq _ _ _ _

theorem hit_slice {u : Pt} {j s : ℕ} (hj : j < J) (hs : s < radius j)
    (hu : u.1 = slot J j s) : (source J θ hθ).hit u ⊆ slice j s u := by
  intro i h
  obtain ⟨hi,hp⟩ := Finset.mem_filter.mp h
  obtain ⟨l,hl,t,ht,a,ha,b,hb,rfl⟩ := index hi
  rw [sites_eq] at hp
  obtain ⟨he,hv⟩ := arms_point hp
  obtain ⟨rfl,rfl⟩ := slot_inj hj hl hs ht (hu.symm.trans he)
  apply Finset.mem_union.mpr
  rcases hv with rfl|rfl
  · exact Or.inl (Finset.mem_image.mpr ⟨b,Finset.mem_range.mpr hb,rfl⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr ha,rfl⟩)


theorem tail {p ρ : ℝ} (hp : p ≤ 2) (hρ : θ ≤ ρ) : (source J θ hθ).Tail p ρ := by
  intro u k hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hh : 0 ≤ ρ := hθ.trans hρ
  let g := source J θ hθ
  let S := (g.hit u).filter fun i => k ≤ (g.sites i).card
  change (∑ i ∈ S, g.cost i) ≤ ρ / (k:ℝ)^p
  rcases S.eq_empty_or_nonempty with hS | ⟨i,hi⟩
  · rw [hS, Finset.sum_empty]
    positivity
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
  obtain ⟨hg,hu⟩ := Finset.mem_filter.mp hm
  obtain ⟨j,hj,s,hs,a,_,b,_,rfl⟩ := index (show i ∈ (source J θ hθ).G from hg)
  dsimp only [g] at he hu
  rw [sites_eq] at he hu
  have hc : S ⊆ slice j s u :=
    (Finset.filter_subset _ _).trans (hit_slice hj hs (arms_point hu).1)
  have hr : 1 ≤ (radius j:ℝ) := by exact_mod_cast radius_pos j
  have hv : (k:ℝ) ≤ 8 * radius j := by
    exact_mod_cast he.trans (arms_size _ _ _ _ (radius_pos j))
  have hk₂ : (k:ℝ)^p ≤ (8*(radius j:ℝ))^2 := by
    refine (Real.rpow_le_rpow_of_exponent_le hk' hp).trans ?_
    rw [Real.rpow_two]
    gcongr
  have hn : (S.card:ℝ) ≤ 2 * radius j := by
    exact_mod_cast (Finset.card_le_card hc).trans (slice_size j s u)
  calc
    _ = (S.card:ℝ) * (θ/(128*(radius j:ℝ)^3)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i h => slice_cost (hc h)
    _ ≤ (2*radius j:ℝ) * (ρ/(128*(radius j:ℝ)^3)) := by gcongr
    _ = ρ / (8*(radius j:ℝ))^2 := by field_simp; ring
    _ ≤ ρ / (k:ℝ)^p := by gcongr


theorem forced {M : Finset ℕ} (hm : M ⊆ (source J θ hθ).G) (hn : M ≠ ∅) :
    lowHistory necStep ((source J θ hθ).faults M) (horizon J) (0,0) = false := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hg := hm hi
  obtain ⟨j,hj,s,hs,a,ha,b,hb,rfl⟩ := index hg
  have he : ∀ v ∈ arms (slot J j s) (radius j) a b, v ∈ (source J θ hθ).faults M := by
    intro v hv
    exact ⟨_,Finset.mem_filter.mpr ⟨hg, by rw [sites_eq]; exact hv⟩, hi⟩
  rw [← slot_eq hj hs]
  simpa only [Nat.cast_zero] using triangle he (2*radius j+s) 0 0
    (by omega) (by omega) (by omega)

theorem failure (J : ℕ) (h1 : θ ≤ 1) :
    1 - exp (-(J * (θ/128))) ≤ ((source J θ hθ).independent (small h1)).prob
      {M | lowHistory necStep ((source J θ hθ).faults M) (horizon J) (0,0) = false} := by
  classical
  let g := source J θ hθ
  let P := g.independent (small h1)
  let A := {M | lowHistory necStep (g.faults M) (horizon J) (0,0) = false}
  have h₀ : 1 ≤ P.prob {∅} + P.prob A := by
    have hh := P.union Set.univ (Finset.univ : Finset Bool)
      (fun b => if b then {∅} else A) (by
        intro M hm _
        by_cases h : M = ∅
        · exact ⟨true, Finset.mem_univ _, by simp [h]⟩
        · exact ⟨false, Finset.mem_univ _, forced hm h⟩)
    have hu : P.prob Set.univ = 1 := by simp [Source.Law.prob,Source.weight,P.total]
    simpa [hu, add_comm] using hh
  have h₂ : P.prob {∅} ≤ exp (-(J * (θ/128))) := by
    rw [← total J θ hθ]
    exact g.empty_prob_le (small h1)
  change 1 - exp _ ≤ P.prob A
  linarith


/-- The probability at a single site can be made arbitrarily close to one at
arbitrarily small intensity, with independent activations. -/
theorem unstable {p ρ δ : ℝ} (hp : p ≤ 2) (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ (g : Source) (hc : ∀ i ∈ g.G, g.cost i ≤ 1) (t : ℕ), g.Tail p ρ ∧
      1 - δ < (g.independent hc).prob
        {M | lowHistory necStep (g.faults M) t (0,0) = false} := by
  let θ := min ρ 1
  have ht : 0 < θ := lt_min hρ one_pos
  have hx : θ ≤ 1 := min_le_right _ _
  obtain ⟨J,hj⟩ := exists_nat_gt (-Real.log δ/(θ/128))
  have he : exp (-(J * (θ/128))) < δ := by
    rw [← Real.exp_log hδ, Real.exp_lt_exp]
    linarith [(div_lt_iff₀ (by positivity : 0 < θ/128)).mp hj]
  exact ⟨source J θ ht.le, small hx, horizon J, tail hp (min_le_left _ _),
    (sub_lt_sub_left he 1).trans_le (failure J hx)⟩

end Gacs.Bursts.Cross

namespace Gacs.Bursts

/-- Critical power for uniform single-site reliability of NEC under bursts. -/
theorem stable_iff (p : ℝ) : Stable p ↔ 2 < p := by
  refine ⟨?_, stable⟩
  intro h
  by_contra! hp
  obtain ⟨ρ,hρ,hh⟩ := h (1/2) (by norm_num)
  obtain ⟨g,hc,t,ht,hf⟩ := Cross.unstable hp hρ (δ := 1/2) (by norm_num)
  linarith [hh g (g.independent hc) ht t (0,0)]

end Gacs.Bursts
