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
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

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

open scoped Classical in
/-- The unrestricted first question from Erdős 584 has a negative answer. -/
theorem erdos_584.parts.i : ¬ (∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < n →
      ∀ G : SimpleGraph (Fin n), (G.edgeFinset.card : ℝ) = δ * (n : ℝ) ^ 2 →
        ∃ H : SimpleGraph (Fin n), H ≤ G ∧
          c * δ ^ 3 * (n : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) ∧
          IsStronglySixCycleConnected H) := by
  sorry

end Erdos584
