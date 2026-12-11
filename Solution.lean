/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Erdős 584, unrestricted first clause

The statement surface follows Formal Conjectures PR #7134. For an arbitrarily
large prime p, the affine point–line incidence graph has no four-cycle and
at least p³ edges on 2p² vertices. See README.md for the exact density scope.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- A cycle bundled with its basepoint. -/
structure Cycle (G : SimpleGraph V) where
  base : V
  walk : G.Walk base base
  isCycle : walk.IsCycle

/-- The edges visited by a cycle. -/
def Cycle.edges {G : SimpleGraph V} (c : Cycle G) : List (Sym2 V) := c.walk.edges

/-- The number of edges in a cycle. -/
def Cycle.length {G : SimpleGraph V} (c : Cycle G) : ℕ := c.walk.length

/-- Two edges are adjacent when they share a vertex. -/
def edgesAdjacent (e e' : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ e'

end SimpleGraph

namespace Erdos584

open SimpleGraph
open scoped Classical

/-- Two distinct edges share an internal cycle of length at most six;
adjacent distinct edges share an internal four-cycle. -/
def IsStronglySixCycleConnected {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f →
    (∃ C : Cycle H, e ∈ C.edges ∧ f ∈ C.edges ∧ C.length ≤ 6) ∧
    (edgesAdjacent e f →
      ∃ C : Cycle H, e ∈ C.edges ∧ f ∈ C.edges ∧ C.length = 4)

private abbrev AffineVertex (K : Type*) := (K × K) ⊕ (K × K)

private def affineAdj {K : Type*} [Field K] : AffineVertex K → AffineVertex K → Prop
  | .inl x, .inr a => x.2 = a.1 * x.1 + a.2
  | .inr a, .inl x => x.2 = a.1 * x.1 + a.2
  | _, _ => False

private def affineGraph (K : Type*) [Field K] : SimpleGraph (AffineVertex K) where
  Adj := affineAdj
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

private theorem affine_quadrilateral {K : Type*} [Field K]
    (x u a b : K × K)
    (hx : x.2 = a.1 * x.1 + a.2) (hu : u.2 = a.1 * u.1 + a.2)
    (h'u : u.2 = b.1 * u.1 + b.2) (h'x : x.2 = b.1 * x.1 + b.2) :
    x = u ∨ a = b := by
  by_cases h : x.1 = u.1
  · left
    exact Prod.ext h (by rw [hx, hu, h])
  · right
    have hzero : (a.1 - b.1) * (x.1 - u.1) = 0 := by
      linear_combination -hx + hu - h'u + h'x
    have hsub : a.1 - b.1 = 0 := (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr h)
    refine Prod.ext (sub_eq_zero.mp hsub) ?_
    linear_combination -hx + h'x - x.1 * hsub

private def QuadrilateralRigid {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

private theorem affine_rigid {K : Type*} [Field K] : QuadrilateralRigid (affineGraph K) := by
  intro a b c d hab hbc hcd hda
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [affineGraph, affineAdj] at hab hbc hcd hda ⊢
  · exact affine_quadrilateral _ _ _ _ hab hbc hcd hda
  · exact (affine_quadrilateral _ _ _ _ hab hda hcd hbc).symm

private def affineEdge {K : Type*} [Field K] (t : K × K × K) :
    (affineGraph K).edgeSet :=
  ⟨s(Sum.inl (t.1, t.2.1 * t.1 + t.2.2), Sum.inr t.2),
    by rfl⟩

private theorem affineEdge_injective (K : Type*) [Field K] :
    Function.Injective (affineEdge (K := K)) := by
  intro t t' h
  have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
  rcases h' with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · have h₁' := Sum.inl.inj h₁
    have hz : t.1 = t'.1 := congrArg (fun z : K × K => z.1) h₁'
    exact Prod.ext hz (Sum.inr.inj h₂)
  · cases h₁

private theorem affine_card_lower (K : Type*) [Field K] [Fintype K] :
    Fintype.card K ^ 3 ≤ (affineGraph K).edgeFinset.card := by
  classical
  rw [SimpleGraph.edgeFinset_card]
  simpa [pow_succ, Fintype.card_prod, mul_assoc] using
    Fintype.card_le_of_injective _ (affineEdge_injective K)

private theorem card_le_one_of_rigid {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hHG : H ≤ G)
    (hG : QuadrilateralRigid G) (hH : IsStronglySixCycleConnected H) :
    H.edgeFinset.card ≤ 1 := by
  classical
  by_contra! hc
  obtain ⟨e, f, he, hf, hef⟩ := Finset.one_lt_card_iff.mp hc
  obtain ⟨C, _, _, _⟩ :=
    (hH e (SimpleGraph.mem_edgeFinset.mp he) f (SimpleGraph.mem_edgeFinset.mp hf) hef).1
  have h3 := C.isCycle.three_le_length
  have h01 : H.Adj (C.walk.getVert 0) (C.walk.getVert 1) :=
    C.walk.adj_getVert_succ (i := 0) (by omega)
  have h12 : H.Adj (C.walk.getVert 1) (C.walk.getVert 2) :=
    C.walk.adj_getVert_succ (i := 1) (by omega)
  have hne : s(C.walk.getVert 0, C.walk.getVert 1) ≠
      s(C.walk.getVert 1, C.walk.getVert 2) := by
    intro h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact h01.ne h'.1
    · have h02 : (0 : ℕ) = 2 := C.isCycle.getVert_injOn'
        (by simp) (by simp; omega) h'.1
      omega
  have hAdj : edgesAdjacent s(C.walk.getVert 0, C.walk.getVert 1)
      s(C.walk.getVert 1, C.walk.getVert 2) :=
    ⟨C.walk.getVert 1, by simp, by simp⟩
  obtain ⟨D, _, _, hlen⟩ :=
    (hH _ h01 _ h12 hne).2 hAdj
  change D.walk.length = 4 at hlen
  have hclose : D.walk.getVert 4 = D.walk.getVert 0 := by
    rw [← hlen, Walk.getVert_length, Walk.getVert_zero]
  have hd01 := D.walk.adj_getVert_succ (i := 0) (by omega)
  have hd12 := D.walk.adj_getVert_succ (i := 1) (by omega)
  have hd23 := D.walk.adj_getVert_succ (i := 2) (by omega)
  have hd30 : H.Adj (D.walk.getVert 3) (D.walk.getVert 0) :=
    hclose ▸ D.walk.adj_getVert_succ (i := 3) (by omega)
  rcases hG _ _ _ _ (hHG hd01) (hHG hd12) (hHG hd23) (hHG hd30) with h02 | h13
  · have h : (0 : ℕ) = 2 := D.isCycle.getVert_injOn' (by simp [hlen])
      (by simp [hlen]) h02
    omega
  · have h : (1 : ℕ) = 3 := D.isCycle.getVert_injOn' (by simp [hlen])
      (by simp [hlen]) h13
    omega

open scoped Classical in
/-- The unrestricted first question from Erdős 584 has a negative answer. -/
theorem erdos_584.parts.i : ¬ (∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
      ∀ G : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) = δ * (n : ℝ) ^ 2 →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          c * δ ^ 3 * (n : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) ∧
          IsStronglySixCycleConnected H) := by
  rintro ⟨c, hc, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (16 / c)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
  let : Fact p.Prime := ⟨hp⟩
  let K := ZMod p
  let : Field K := inferInstanceAs (Field (ZMod p))
  let n := 2 * p ^ 2
  have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos hp.pos 2)
  have hcard : Fintype.card (AffineVertex K) = n := by
    simp [K, n, Fintype.card_sum, Fintype.card_prod, ZMod.card, pow_two, two_mul]
  let e : AffineVertex K ≃ Fin n := (Fintype.equivFin _).trans (finCongr hcard)
  let G := (affineGraph K).comap e.symm
  let iso : G ≃g affineGraph K := ⟨e.symm, Iff.rfl⟩
  have hE : p ^ 3 ≤ G.edgeFinset.card := by
    rw [iso.card_edgeFinset_eq]
    simpa [K, ZMod.card] using affine_card_lower K
  have hrigid : QuadrilateralRigid G := by
    intro a b d e' ha hb hd he
    rcases affine_rigid (e.symm a) (e.symm b) (e.symm d) (e.symm e') ha hb hd he with hd' | he'
    · exact Or.inl (e.symm.injective hd')
    · exact Or.inr (e.symm.injective he')
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnEq : (n : ℝ) = 2 * (p : ℝ) ^ 2 := by simp [n]
  have hER : (p : ℝ) ^ 3 ≤ (G.edgeFinset.card : ℝ) := by exact_mod_cast hE
  let δ : ℝ := (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have hδeq : (G.edgeFinset.card : ℝ) = δ * (n : ℝ) ^ 2 := by
    exact (div_mul_cancel₀ _ (by positivity : (n : ℝ) ^ 2 ≠ 0)).symm
  have hδle : 1 / (4 * (p : ℝ)) ≤ δ := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2
    calc
      1 / (4 * (p : ℝ)) * (n : ℝ) ^ 2 = (p : ℝ) ^ 3 := by
        rw [hnEq]
        field_simp [hpR.ne']; ring
      _ ≤ _ := hER
  have hδpos : 0 < δ := lt_of_lt_of_le (by positivity) hδle
  obtain ⟨H, hHG, hcH, hstrong⟩ := h δ hδpos n hn G hδeq
  have hsmall : (H.edgeFinset.card : ℝ) ≤ 1 := by
    exact_mod_cast card_le_one_of_rigid hHG hrigid hstrong
  have hpLarge : 16 / c < (p : ℝ) :=
    hN.trans_le (by exact_mod_cast hpN)
  have hcLarge : 16 < (p : ℝ) * c := (div_lt_iff₀ hc).1 hpLarge
  have hcalc : c * (1 / (4 * (p : ℝ))) ^ 3 * (n : ℝ) ^ 2 = c * (p : ℝ) / 16 := by
    rw [hnEq]
    field_simp [hpR.ne']; ring
  have hmon : c * (1 / (4 * (p : ℝ))) ^ 3 * (n : ℝ) ^ 2 ≤
      c * δ ^ 3 * (n : ℝ) ^ 2 := by
    gcongr
  linarith [hmon.trans (hcH.trans hsmall), hcalc]

end Erdos584
