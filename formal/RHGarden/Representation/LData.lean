import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Copyright (c) 2026 Future Technologies Laboratory LLC.

# Finite L-data and information-preserving changes of representation

This file is the abstract layer of the "representation change" programme.

* `LData` records the spectral content of a finite-field style L-function
  `L(T) = ∏ (1 - α T)`: a weight `q > 0` and the multiset of eigenvalues `α`
  (inverse roots). Under `T = q^{-s}` a root `α` gives zeros at the `s` with
  `q^s = α`.
* `LData.Symmetric` is the functional equation: the eigenvalues are permuted by
  `α ↦ q / conj α`, the finite-field form of `s ↦ 1 - conj s`.
* `LData.OnCriticalLine` is the Riemann hypothesis for the data: `‖α‖ = √q`.
  `norm_cpow_eq_sqrt_iff_re_eq_half` shows this is literally `Re s = 1/2`.
* `RepresentationChange` is a map between two kinds of objects that preserves
  their L-data. Every property of L-data transfers along it, in both
  directions, with no extra work. That is the formal content of "the same
  information in another representation".

Nothing here proves a Riemann hypothesis. `SymmetryAlone.lean` shows that
symmetry by itself cannot force the critical line.
-/

noncomputable section

namespace RHGarden.Representation

/-- Spectral data of a finite L-function `∏ (1 - α T)` with weight `q`. -/
structure LData where
  q : ℝ
  q_pos : 0 < q
  roots : Multiset ℂ

namespace LData

/-- Functional-equation symmetry: `α ↦ q / conj α` permutes the eigenvalues. -/
def Symmetric (L : LData) : Prop :=
  L.roots.map (fun α => (L.q : ℂ) / (starRingEnd ℂ) α) = L.roots

/-- Riemann hypothesis for the data: every eigenvalue has absolute value `√q`. -/
def OnCriticalLine (L : LData) : Prop :=
  ∀ α ∈ L.roots, ‖α‖ = Real.sqrt L.q

end LData

/-- The eigenvalue picture and the zero picture agree: for `q > 1`,
`‖q^s‖ = √q` exactly when `Re s = 1/2`. -/
theorem norm_cpow_eq_sqrt_iff_re_eq_half {q : ℝ} (hq : 1 < q) (s : ℂ) :
    ‖(q : ℂ) ^ s‖ = Real.sqrt q ↔ s.re = 1 / 2 := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Real.sqrt_eq_rpow]
  constructor
  · intro h
    exact le_antisymm ((Real.rpow_le_rpow_left_iff hq).1 h.le)
      ((Real.rpow_le_rpow_left_iff hq).1 h.ge)
  · intro h
    rw [h]

/-- A change of representation between two kinds of objects, each carrying
L-data, that preserves the L-data. Example to keep in mind: elliptic curves over
`ℚ` and weight-two newforms, with `a_p` read off point counts on one side and
Hecke eigenvalues on the other (modularity). -/
structure RepresentationChange {X Y : Type*} (lx : X → LData) (ly : Y → LData) where
  toFun : X → Y
  preserves : ∀ x, ly (toFun x) = lx x

namespace RepresentationChange

variable {X Y : Type*} {lx : X → LData} {ly : Y → LData}

/-- Any property of L-data moves across a representation change. -/
theorem transfer (f : RepresentationChange lx ly) (P : LData → Prop) (x : X) :
    P (ly (f.toFun x)) ↔ P (lx x) := by
  rw [f.preserves x]

theorem onCriticalLine_iff (f : RepresentationChange lx ly) (x : X) :
    (ly (f.toFun x)).OnCriticalLine ↔ (lx x).OnCriticalLine :=
  f.transfer LData.OnCriticalLine x

theorem symmetric_iff (f : RepresentationChange lx ly) (x : X) :
    (ly (f.toFun x)).Symmetric ↔ (lx x).Symmetric :=
  f.transfer LData.Symmetric x

/-- Representation changes compose. -/
def comp {Z : Type*} {lz : Z → LData}
    (g : RepresentationChange ly lz) (f : RepresentationChange lx ly) :
    RepresentationChange lx lz where
  toFun := g.toFun ∘ f.toFun
  preserves x := by
    simp only [Function.comp_apply, g.preserves, f.preserves]

end RepresentationChange

end RHGarden.Representation
