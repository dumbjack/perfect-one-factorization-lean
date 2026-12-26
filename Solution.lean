/-
Copyright 2026 Hong Haomiao (洪浩淼). Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open SimpleGraph

namespace OneFactorization

/-- A 1-factorization of the complete graph $K_m$: a colouring of its edges with $m - 1$ colours
such that edges with a common end have different colours. Each colour class is then a perfect
matching. -/
def IsOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A perfect 1-factorization of $K_m$: a 1-factorization in which the union of any two colour
classes is connected. The union of two perfect matchings is a disjoint union of even cycles, so
it is connected exactly when it is a Hamiltonian cycle. -/
def IsPerfectOneFactorization {m : ℕ} (c : Sym2 (Fin m) → Fin (m - 1)) : Prop :=
  IsOneFactorization c ∧
    ∀ i j, i ≠ j → (SimpleGraph.fromRel fun u v ↦ c s(u, v) = i ∨ c s(u, v) = j).Connected

/-! ### Helper lemmas for transporting perfect 1-factorizations and arithmetic in `ZMod p` -/

private lemma exists_perfectOneFactorization_of_equiv {m : ℕ} {α β : Type*}
    (eV : Fin m ≃ α) (eC : Fin (m - 1) ≃ β)
    (f : α → α → β)
    (hf_symm : ∀ a b, f a b = f b a)
    (hf_inj : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → f a b ≠ f a c)
    (hf_conn : ∀ i j : β, i ≠ j →
      (SimpleGraph.fromRel fun a b ↦ f a b = i ∨ f a b = j).Connected) :
    ∃ c : Sym2 (Fin m) → Fin (m - 1), IsPerfectOneFactorization c := by
  let c : Sym2 (Fin m) → Fin (m - 1) :=
    Sym2.lift ⟨fun u v ↦ eC.symm (f (eV u) (eV v)),
      fun u v ↦ congrArg eC.symm (hf_symm (eV u) (eV v))⟩
  refine ⟨c, ?_, ?_⟩
  · intro u v w huv huw hvw
    change eC.symm (f (eV u) (eV v)) ≠ eC.symm (f (eV u) (eV w))
    intro h
    exact hf_inj (eV u) (eV v) (eV w)
      (eV.injective.ne huv) (eV.injective.ne huw) (eV.injective.ne hvw)
      (eC.symm.injective h)
  · intro i j hij
    have hconn := hf_conn (eC i) (eC j) (eC.injective.ne hij)
    let G₁ := SimpleGraph.fromRel fun u v : Fin m ↦ c s(u, v) = i ∨ c s(u, v) = j
    let G₂ := SimpleGraph.fromRel fun a b : α ↦ f a b = eC i ∨ f a b = eC j
    let φ : G₂ →g G₁ :=
      { toFun := eV.symm
        map_rel' := by
          intro a b hab
          rcases hab with ⟨hne, hrel⟩
          refine ⟨eV.symm.injective.ne hne, ?_⟩
          have hsym : ∀ x y : α,
              (f x y = eC i ∨ f x y = eC j) →
                (c s(eV.symm x, eV.symm y) = i ∨ c s(eV.symm x, eV.symm y) = j) := by
            intro x y hxy
            change eC.symm (f (eV (eV.symm x)) (eV (eV.symm y))) = i ∨
              eC.symm (f (eV (eV.symm x)) (eV (eV.symm y))) = j
            simpa [Equiv.apply_symm_apply] using hxy.imp
              (fun h ↦ by rw [h, Equiv.symm_apply_apply])
              (fun h ↦ by rw [h, Equiv.symm_apply_apply])
          rcases hrel with h | h
          · exact Or.inl (hsym a b h)
          · exact Or.inr (hsym b a h) }
    have : Nonempty α := hconn.nonempty
    have : Nonempty (Fin m) := ⟨eV.symm (Classical.arbitrary α)⟩
    refine ⟨fun u v ↦ ?_⟩
    have hreach : G₂.Reachable (eV u) (eV v) := hconn (eV u) (eV v)
    simpa [φ, Equiv.symm_apply_apply] using hreach.map φ

private lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (2 : ZMod p) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hp_eq : p = 2 := le_antisymm hle hp2
  rw [hp_eq] at hodd
  exact (by decide : ¬ Odd 2) hodd

private lemma exists_nat_mul_eq_zmod {p : ℕ} [Fact p.Prime] {s : ZMod p} (hs : s ≠ 0)
    (x : ZMod p) : ∃ k : ℕ, (k : ZMod p) * s = x := by
  refine ⟨(x * s⁻¹).val, ?_⟩
  rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hs, mul_one]

private lemma adj_fromRel_of_left {α β : Type*} {f : α → α → β} {i j : β}
    {a b : α} (hne : a ≠ b) (h : f a b = i) :
    (SimpleGraph.fromRel fun x y ↦ f x y = i ∨ f x y = j).Adj a b :=
  ⟨hne, Or.inl (Or.inl h)⟩

private lemma adj_fromRel_of_right {α β : Type*} {f : α → α → β} {i j : β}
    {a b : α} (hne : a ≠ b) (h : f a b = j) :
    (SimpleGraph.fromRel fun x y ↦ f x y = i ∨ f x y = j).Adj a b :=
  ⟨hne, Or.inl (Or.inr h)⟩

private lemma reachable_of_eq_or_adj {α : Type*} {G : SimpleGraph α} {a b c : α}
    (h1 : G.Reachable a b) (h2 : b ≠ c → G.Adj b c) : G.Reachable a c := by
  by_cases hbc : b = c
  · rwa [← hbc]
  · exact h1.trans (h2 hbc).reachable

/-! ### Kotzig's $GK_{p+1}$ construction for $K_{p+1}$ -/

private noncomputable def gkColor {p : ℕ} : Option (ZMod p) → Option (ZMod p) → ZMod p
  | none, none => 0
  | none, some x => x
  | some x, none => x
  | some x, some y => (x + y) * (2 : ZMod p)⁻¹

private lemma gkColor_symm {p : ℕ} (a b : Option (ZMod p)) :
    gkColor a b = gkColor b a := by
  cases a <;> cases b <;> simp [gkColor, add_comm]

private lemma gkColor_inj {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (a b c : Option (ZMod p)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    gkColor a b ≠ gkColor a c := by
  have hinv : ((2 : ZMod p)⁻¹) ≠ 0 := inv_ne_zero h2
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some x =>
      cases c with
      | none => exact (hac rfl).elim
      | some y =>
        simp only [gkColor]
        intro hxy
        exact hbc (congrArg some hxy)
  | some x =>
    cases b with
    | none =>
      cases c with
      | none => exact (hbc rfl).elim
      | some z =>
        simp only [gkColor]
        intro h
        have h' : x * 2 = x + z := by
          have := congrArg (· * (2 : ZMod p)) h
          simpa [mul_assoc, inv_mul_cancel₀ h2] using this
        have hxz : x = z := by
          have : x + x = x + z := by linear_combination h'
          exact add_left_cancel this
        exact hac (congrArg some hxz)
    | some y =>
      cases c with
      | none =>
        simp only [gkColor]
        intro h
        have h' : x + y = x * 2 := by
          have := congrArg (· * (2 : ZMod p)) h
          simpa [mul_assoc, inv_mul_cancel₀ h2] using this
        have hxy : x = y := by
          have : x + x = x + y := by linear_combination -h'
          exact add_left_cancel this
        exact hab (congrArg some hxy)
      | some z =>
        simp only [gkColor]
        intro h
        have h' : x + y = x + z := mul_right_cancel₀ hinv h
        exact hbc (congrArg some (add_left_cancel h'))

private lemma gkColor_conn {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (i j : ZMod p) (hij : i ≠ j) :
    (SimpleGraph.fromRel fun a b : Option (ZMod p) ↦
      gkColor a b = i ∨ gkColor a b = j).Connected := by
  let G := SimpleGraph.fromRel fun a b : Option (ZMod p) ↦ gkColor a b = i ∨ gkColor a b = j
  set d : ZMod p := j - i
  have hd : d ≠ 0 := sub_ne_zero.mpr hij.symm
  have h2d : (2 : ZMod p) * d ≠ 0 := mul_ne_zero h2 hd
  have hstep : ∀ k : ℕ, G.Reachable none (some (i + (k : ZMod p) * (2 * d))) := by
    intro k
    induction k with
    | zero =>
      simpa using (adj_fromRel_of_left (f := gkColor) (i := i) (j := j)
        (a := none) (b := some i) (by simp) (by simp [gkColor])).reachable
    | succ k ih =>
      have hmid : G.Reachable none (some (i - (k : ZMod p) * (2 * d))) := by
        refine reachable_of_eq_or_adj ih (fun hne ↦ ?_)
        refine adj_fromRel_of_left (f := gkColor) (i := i) (j := j) hne ?_
        simp only [gkColor]
        have hsum : (i + (k : ZMod p) * (2 * d)) + (i - (k : ZMod p) * (2 * d)) = i * 2 := by ring
        rw [hsum, mul_assoc, mul_inv_cancel₀ h2, mul_one]
      refine reachable_of_eq_or_adj hmid (fun hne ↦ ?_)
      refine adj_fromRel_of_right (f := gkColor) (i := i) (j := j) hne ?_
      simp only [gkColor]
      have hsum : (i - (k : ZMod p) * (2 * d)) + (i + ((k + 1 : ℕ) : ZMod p) * (2 * d)) =
          j * 2 := by
        push_cast
        simp only [d]
        ring
      rw [hsum, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have hall : ∀ v : Option (ZMod p), G.Reachable none v := by
    intro v
    cases v with
    | none => exact SimpleGraph.Reachable.refl none
    | some x =>
      obtain ⟨k, hk⟩ := exists_nat_mul_eq_zmod h2d (x - i)
      have hx : i + (k : ZMod p) * (2 * d) = x := by rw [hk]; ring
      rw [← hx]
      exact hstep k
  exact ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩

/--
$K_{p+1}$ has a perfect 1-factorization for every odd prime $p$ [Wa97].
-/
theorem perfect_one_factorization_conjecture.variants.prime_add_one (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (p + 1)) → Fin (p + 1 - 1), IsPerfectOneFactorization c := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hodd
  have hV : Fintype.card (Fin (p + 1)) = Fintype.card (Option (ZMod p)) := by
    simp [ZMod.card]
  have hC : Fintype.card (Fin (p + 1 - 1)) = Fintype.card (ZMod p) := by
    simp [ZMod.card]
  exact exists_perfectOneFactorization_of_equiv
    (Fintype.equivOfCardEq hV) (Fintype.equivOfCardEq hC)
    gkColor gkColor_symm (gkColor_inj h2) (gkColor_conn h2)

/-! ### Anderson–Nakamura $GA_{2p}$ construction for $K_{2p}$ -/

private noncomputable def gaColor {p : ℕ} :
    Bool × ZMod p → Bool × ZMod p → ZMod p ⊕ {d : ZMod p // d ≠ 0}
  | (false, x), (false, y) => Sum.inl ((x + y) * (2 : ZMod p)⁻¹)
  | (true, x), (true, y) => Sum.inl ((x + y) * (2 : ZMod p)⁻¹)
  | (false, x), (true, y) =>
      if h : y - x = 0 then Sum.inl x else Sum.inr ⟨y - x, h⟩
  | (true, y), (false, x) =>
      if h : y - x = 0 then Sum.inl x else Sum.inr ⟨y - x, h⟩

private lemma gaColor_symm {p : ℕ} (a b : Bool × ZMod p) :
    gaColor a b = gaColor b a := by
  rcases a with ⟨sa, x⟩
  rcases b with ⟨sb, y⟩
  cases sa <;> cases sb <;> simp [gaColor, add_comm]

private lemma gaColor_inj {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (a b c : Bool × ZMod p) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    gaColor a b ≠ gaColor a c := by
  have hinv : ((2 : ZMod p)⁻¹) ≠ 0 := inv_ne_zero h2
  rcases a with ⟨sa, x⟩
  rcases b with ⟨sb, y⟩
  rcases c with ⟨sc, z⟩
  cases sa <;> cases sb <;> cases sc
  · -- (false, x), (false, y), (false, z)
    simp only [gaColor, ne_eq, Sum.inl.injEq]
    intro h
    exact hbc (by rw [add_left_cancel (mul_right_cancel₀ hinv h)])
  · -- (false, x), (false, y), (true, z)
    simp only [gaColor]
    split_ifs with hzx
    · simp only [ne_eq, Sum.inl.injEq]
      intro h
      have h' : x + y = x * 2 := by
        have := congrArg (· * (2 : ZMod p)) h
        simpa [mul_assoc, inv_mul_cancel₀ h2] using this
      have hxy : x = y := by
        have : x + x = x + y := by linear_combination -h'
        exact add_left_cancel this
      exact hab (by rw [hxy])
    · simp
  · -- (false, x), (true, y), (false, z)
    simp only [gaColor]
    split_ifs with hyx
    · simp only [ne_eq, Sum.inl.injEq]
      intro h
      have h' : x * 2 = x + z := by
        have := congrArg (· * (2 : ZMod p)) h
        simpa [mul_assoc, inv_mul_cancel₀ h2] using this
      have hxz : x = z := by
        have : x + x = x + z := by linear_combination h'
        exact add_left_cancel this
      exact hac (by rw [hxz])
    · simp
  · -- (false, x), (true, y), (true, z)
    simp only [gaColor]
    split_ifs with hyx hzx hzx
    · have hy : y = x := sub_eq_zero.mp hyx
      have hz : z = x := sub_eq_zero.mp hzx
      exact (hbc (by rw [hy, hz])).elim
    · simp
    · simp
    · simp only [ne_eq, Sum.inr.injEq, Subtype.mk.injEq]
      intro h
      exact hbc (by rw [sub_left_inj.mp h])
  · -- (true, x), (false, y), (false, z)
    simp only [gaColor]
    split_ifs with hxy hxz hxz
    · have hy : y = x := (sub_eq_zero.mp hxy).symm
      have hz : z = x := (sub_eq_zero.mp hxz).symm
      exact (hbc (by rw [hy, hz])).elim
    · simp
    · simp
    · simp only [ne_eq, Sum.inr.injEq, Subtype.mk.injEq]
      intro h
      exact hbc (by rw [sub_right_inj.mp h])
  · -- (true, x), (false, y), (true, z)
    simp only [gaColor]
    split_ifs with hxy
    · have hy : y = x := (sub_eq_zero.mp hxy).symm
      subst hy
      simp only [ne_eq, Sum.inl.injEq]
      intro h
      have h' : y * 2 = y + z := by
        have := congrArg (· * (2 : ZMod p)) h
        simpa [mul_assoc, inv_mul_cancel₀ h2] using this
      have hyz : y = z := by
        have : y + y = y + z := by linear_combination h'
        exact add_left_cancel this
      exact hac (by rw [hyz])
    · simp
  · -- (true, x), (true, y), (false, z)
    simp only [gaColor]
    split_ifs with hxz
    · have hz : z = x := (sub_eq_zero.mp hxz).symm
      subst hz
      simp only [ne_eq, Sum.inl.injEq]
      intro h
      have h' : z + y = z * 2 := by
        have := congrArg (· * (2 : ZMod p)) h
        simpa [mul_assoc, inv_mul_cancel₀ h2] using this
      have hzy : z = y := by
        have : z + z = z + y := by linear_combination -h'
        exact add_left_cancel this
      exact hab (by rw [hzy])
    · simp
  · -- (true, x), (true, y), (true, z)
    simp only [gaColor, ne_eq, Sum.inl.injEq]
    intro h
    exact hbc (by rw [add_left_cancel (mul_right_cancel₀ hinv h)])

private lemma gaColor_cross_eq_inl {p : ℕ} (x : ZMod p) :
    gaColor (false, x) (true, x) = Sum.inl x := by
  simp [gaColor]

private lemma gaColor_cross_eq_inr {p : ℕ} (x : ZMod p) (d : {d : ZMod p // d ≠ 0}) :
    gaColor (false, x) (true, x + d.1) = Sum.inr d := by
  have hsub : x + d.1 - x = d.1 := by ring
  simp only [gaColor, hsub, d.2, ↓reduceDIte]

private lemma gaColor_cross_sub_eq_inr {p : ℕ} (y : ZMod p) (d : {d : ZMod p // d ≠ 0}) :
    gaColor (false, y - d.1) (true, y) = Sum.inr d := by
  have hsub : y - (y - d.1) = d.1 := by ring
  simp only [gaColor, hsub, d.2, ↓reduceDIte]

private lemma gaColor_conn_inl_inl {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (k l : ZMod p) (hkl : k ≠ l) :
    (SimpleGraph.fromRel fun a b : Bool × ZMod p ↦
      gaColor a b = Sum.inl k ∨ gaColor a b = Sum.inl l).Connected := by
  let G := SimpleGraph.fromRel fun a b : Bool × ZMod p ↦
    gaColor a b = Sum.inl k ∨ gaColor a b = Sum.inl l
  set d : ZMod p := l - k
  have hd : d ≠ 0 := sub_ne_zero.mpr hkl.symm
  have h2d : (2 : ZMod p) * d ≠ 0 := mul_ne_zero h2 hd
  have hside : ∀ (s : Bool) (m : ℕ), G.Reachable (s, k) (s, k + (m : ZMod p) * (2 * d)) := by
    intro s m
    induction m with
    | zero => simp
    | succ m ih =>
      have hmid : G.Reachable (s, k) (s, k - (m : ZMod p) * (2 * d)) := by
        refine reachable_of_eq_or_adj ih (fun hne ↦ ?_)
        refine adj_fromRel_of_left (f := gaColor) (i := Sum.inl k) (j := Sum.inl l) hne ?_
        have hsum : (k + (m : ZMod p) * (2 * d)) + (k - (m : ZMod p) * (2 * d)) = k * 2 := by ring
        cases s <;> simp only [gaColor, hsum, mul_assoc, mul_inv_cancel₀ h2, mul_one]
      refine reachable_of_eq_or_adj hmid (fun hne ↦ ?_)
      refine adj_fromRel_of_right (f := gaColor) (i := Sum.inl k) (j := Sum.inl l) hne ?_
      have hsum : (k - (m : ZMod p) * (2 * d)) + (k + ((m + 1 : ℕ) : ZMod p) * (2 * d)) =
          l * 2 := by
        push_cast
        simp only [d]
        ring
      cases s <;> simp only [gaColor, hsum, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have hcross : G.Reachable (false, k) (true, k) :=
    (adj_fromRel_of_left (f := gaColor) (i := Sum.inl k) (j := Sum.inl l)
      (a := (false, k)) (b := (true, k)) (by simp) (gaColor_cross_eq_inl k)).reachable
  have hall : ∀ v : Bool × ZMod p, G.Reachable (false, k) v := by
    rintro ⟨s, x⟩
    obtain ⟨m, hm⟩ := exists_nat_mul_eq_zmod h2d (x - k)
    have hx : k + (m : ZMod p) * (2 * d) = x := by rw [hm]; ring
    rw [← hx]
    cases s
    · exact hside false m
    · exact hcross.trans (hside true m)
  exact ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩

private lemma gaColor_conn_inr_inr {p : ℕ} [Fact p.Prime]
    (d₁ d₂ : {d : ZMod p // d ≠ 0}) (hd : d₁ ≠ d₂) :
    (SimpleGraph.fromRel fun a b : Bool × ZMod p ↦
      gaColor a b = Sum.inr d₁ ∨ gaColor a b = Sum.inr d₂).Connected := by
  let G := SimpleGraph.fromRel fun a b : Bool × ZMod p ↦
    gaColor a b = Sum.inr d₁ ∨ gaColor a b = Sum.inr d₂
  have hdiff : d₁.1 - d₂.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hd (Subtype.ext h))
  have hstep : ∀ m : ℕ, G.Reachable (false, 0) (false, (m : ZMod p) * (d₁.1 - d₂.1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      set x : ZMod p := (m : ZMod p) * (d₁.1 - d₂.1)
      have h1 : G.Adj (false, x) (true, x + d₁.1) :=
        adj_fromRel_of_left (f := gaColor) (i := Sum.inr d₁) (j := Sum.inr d₂)
          (by simp) (gaColor_cross_eq_inr x d₁)
      have h2 : G.Adj (false, x + d₁.1 - d₂.1) (true, x + d₁.1) :=
        adj_fromRel_of_right (f := gaColor) (i := Sum.inr d₁) (j := Sum.inr d₂)
          (by simp) (gaColor_cross_sub_eq_inr (x + d₁.1) d₂)
      have hnext : x + d₁.1 - d₂.1 = ((m + 1 : ℕ) : ZMod p) * (d₁.1 - d₂.1) := by
        push_cast; simp only [x]; ring
      rw [← hnext]
      exact ih.trans (h1.reachable.trans h2.symm.reachable)
  have hfalse : ∀ x : ZMod p, G.Reachable (false, 0) (false, x) := by
    intro x
    obtain ⟨m, hm⟩ := exists_nat_mul_eq_zmod hdiff x
    rw [← hm]
    exact hstep m
  have hall : ∀ v : Bool × ZMod p, G.Reachable (false, 0) v := by
    rintro ⟨s, x⟩
    cases s
    · exact hfalse x
    · have hadj : G.Adj (false, x - d₁.1) (true, x) := by
        refine adj_fromRel_of_left (f := gaColor) (i := Sum.inr d₁) (j := Sum.inr d₂)
          (by simp) ?_
        have hx : (x - d₁.1) + d₁.1 = x := by ring
        simpa [hx] using gaColor_cross_eq_inr (x - d₁.1) d₁
      exact (hfalse (x - d₁.1)).trans hadj.reachable
  exact ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩

private lemma gaColor_conn_inl_inr {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (k : ZMod p) (d : {d : ZMod p // d ≠ 0}) :
    (SimpleGraph.fromRel fun a b : Bool × ZMod p ↦
      gaColor a b = Sum.inl k ∨ gaColor a b = Sum.inr d).Connected := by
  let G := SimpleGraph.fromRel fun a b : Bool × ZMod p ↦
    gaColor a b = Sum.inl k ∨ gaColor a b = Sum.inr d
  have hneg2d : -(2 : ZMod p) * d.1 ≠ 0 := by
    rw [neg_mul]
    exact neg_ne_zero.mpr (mul_ne_zero h2 d.2)
  have hstep : ∀ m : ℕ, G.Reachable (false, k) (true, k + (m : ZMod p) * (-(2 : ZMod p) * d.1)) := by
    intro m
    induction m with
    | zero =>
      simpa using (adj_fromRel_of_left (f := gaColor) (i := Sum.inl k) (j := Sum.inr d)
        (a := (false, k)) (b := (true, k)) (by simp) (gaColor_cross_eq_inl k)).reachable
    | succ m ih =>
      set y : ZMod p := k + (m : ZMod p) * (-(2 : ZMod p) * d.1)
      -- Step 1: (true, y) ~ (false, y - d) via G_d
      have h1 : G.Reachable (false, k) (false, y - d.1) := by
        have hadj : G.Adj (false, y - d.1) (true, y) :=
          adj_fromRel_of_right (f := gaColor) (i := Sum.inl k) (j := Sum.inr d)
            (by simp) (gaColor_cross_sub_eq_inr y d)
        exact ih.trans hadj.symm.reachable
      -- Step 2: (false, y - d) ~ (false, 2k - (y - d)) via F_k
      have h2r : G.Reachable (false, k) (false, 2 * k - (y - d.1)) := by
        refine reachable_of_eq_or_adj h1 (fun hne ↦ ?_)
        refine adj_fromRel_of_left (f := gaColor) (i := Sum.inl k) (j := Sum.inr d) hne ?_
        have hsum : (y - d.1) + (2 * k - (y - d.1)) = k * 2 := by ring
        simp only [gaColor, hsum, mul_assoc, mul_inv_cancel₀ h2, mul_one]
      -- Step 3: (false, 2k - y + d) ~ (true, 2k - y + 2d) via G_d
      have h3r : G.Reachable (false, k) (true, 2 * k - (y - d.1) + d.1) := by
        have hadj : G.Adj (false, 2 * k - (y - d.1)) (true, 2 * k - (y - d.1) + d.1) :=
          adj_fromRel_of_right (f := gaColor) (i := Sum.inl k) (j := Sum.inr d)
            (by simp) (gaColor_cross_eq_inr (2 * k - (y - d.1)) d)
        exact h2r.trans hadj.reachable
      -- Step 4: (true, 2k - y + 2d) ~ (true, y - 2d) via F_k
      have htarget : k + ((m + 1 : ℕ) : ZMod p) * (-(2 : ZMod p) * d.1) = y - 2 * d.1 := by
        push_cast; simp only [y]; ring
      rw [htarget]
      refine reachable_of_eq_or_adj h3r (fun hne ↦ ?_)
      refine adj_fromRel_of_left (f := gaColor) (i := Sum.inl k) (j := Sum.inr d) hne ?_
      have hsum : (2 * k - (y - d.1) + d.1) + (y - 2 * d.1) = k * 2 := by ring
      simp only [gaColor, hsum, mul_assoc, mul_inv_cancel₀ h2, mul_one]
  have htrue : ∀ y : ZMod p, G.Reachable (false, k) (true, y) := by
    intro y
    obtain ⟨m, hm⟩ := exists_nat_mul_eq_zmod hneg2d (y - k)
    have hy : k + (m : ZMod p) * (-(2 : ZMod p) * d.1) = y := by rw [hm]; ring
    rw [← hy]
    exact hstep m
  have hall : ∀ v : Bool × ZMod p, G.Reachable (false, k) v := by
    rintro ⟨s, x⟩
    cases s
    · have hadj : G.Adj (false, x) (true, x + d.1) :=
        adj_fromRel_of_right (f := gaColor) (i := Sum.inl k) (j := Sum.inr d)
          (by simp) (gaColor_cross_eq_inr x d)
      exact (htrue (x + d.1)).trans hadj.symm.reachable
    · exact htrue x
  exact ⟨fun u v ↦ (hall u).symm.trans (hall v)⟩

private lemma gaColor_conn {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (i j : ZMod p ⊕ {d : ZMod p // d ≠ 0}) (hij : i ≠ j) :
    (SimpleGraph.fromRel fun a b : Bool × ZMod p ↦ gaColor a b = i ∨ gaColor a b = j).Connected := by
  rcases i with k | d₁ <;> rcases j with l | d₂
  · exact gaColor_conn_inl_inl h2 k l (fun h ↦ hij (congrArg Sum.inl h))
  · exact gaColor_conn_inl_inr h2 k d₂
  · have hconn := gaColor_conn_inl_inr h2 l d₁
    convert hconn using 2
    ext a b
    exact or_comm
  · exact gaColor_conn_inr_inr d₁ d₂ (fun h ↦ hij (congrArg Sum.inr h))

/--
$K_{2p}$ has a perfect 1-factorization for every odd prime $p$ (Anderson; Nakamura) [Wa97].
-/
theorem perfect_one_factorization_conjecture.variants.two_mul_prime (p : ℕ) (hp : p.Prime)
    (hodd : Odd p) : ∃ c : Sym2 (Fin (2 * p)) → Fin (2 * p - 1), IsPerfectOneFactorization c := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp hodd
  have hp_pos : 1 ≤ p := hp.one_le
  have hV : Fintype.card (Fin (2 * p)) = Fintype.card (Bool × ZMod p) := by
    simp [ZMod.card]
  have hC : Fintype.card (Fin (2 * p - 1)) = Fintype.card (ZMod p ⊕ {d : ZMod p // d ≠ 0}) := by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ZMod.card]
    omega
  exact exists_perfectOneFactorization_of_equiv
    (Fintype.equivOfCardEq hV) (Fintype.equivOfCardEq hC)
    gaColor gaColor_symm (gaColor_inj h2) (gaColor_conn h2)

end OneFactorization
