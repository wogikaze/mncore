/-! # The fragment of Mathlib the development uses

The development does not depend on Mathlib.  The few Mathlib facts the proofs
relied on are restated here with Mathlib's definitions, so the proofs go
through unchanged:

* `Fin.val_ofNat_lit` — the value of a `Fin n` numeral is the numeral modulo
  `n` (Mathlib's `Fin.val_ofNat` simp normal form);
* `guard_true_eq_pure` — `guard True` is `pure ()` (Mathlib's `guard_true`);
* predicate sets: the non-interference modules (`InputDependence` …
  `ALUReadSetBound`) describe read footprints as sets of PE-memory words, with
  `∪`, `⊆`, `∅`, `Set.univ`, complements and set-builder notation.

The set API lives in the `ProofsLean` namespace and its notations `{x | p x}`
and `sᶜ` are scoped to it.  If the project ever depends on Mathlib again,
delete this module and import `Mathlib.Data.Set.Basic` instead.

No `sorry`, no `admit`, no `native_decide`, no new axioms.
-/

/-- The value of a `Fin n` numeral is the numeral modulo `n`. -/
@[simp] theorem Fin.val_ofNat_lit {n a : Nat} [NeZero n] :
    (no_index (OfNat.ofNat a : Fin n)).val = a % n := rfl

/-- `guard True` succeeds (Mathlib's `guard_true` simp normal form). -/
@[simp] theorem guard_true_eq_pure {f : Type → Type} [Alternative f] :
    (guard True : f Unit) = pure () := by
  simp [guard]

namespace ProofsLean

universe u

/-- A set of elements of `α`, as a predicate. -/
def Set (α : Type u) : Type u := α → Prop

/-- The set of elements satisfying `p`. -/
def setOf {α : Type u} (p : α → Prop) : Set α := p

namespace Set

variable {α : Type u}

instance : Membership α (Set α) := ⟨fun s a => s a⟩

/-- Inclusion of predicate sets. -/
protected def Subset (s t : Set α) : Prop := ∀ ⦃a⦄, a ∈ s → a ∈ t

instance : LE (Set α) := ⟨Set.Subset⟩
instance : HasSubset (Set α) := ⟨(· ≤ ·)⟩
instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

/-- The set of all elements. -/
def univ : Set α := fun _ => True

/-- Union of predicate sets. -/
protected def union (s t : Set α) : Set α := fun a => a ∈ s ∨ a ∈ t

instance : Union (Set α) := ⟨Set.union⟩

/-- Complement of a predicate set. -/
protected def compl (s : Set α) : Set α := fun a => ¬ a ∈ s

theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t :=
  funext fun a => propext (h a)

@[simp] theorem mem_ofPred_eq {a : α} {p : α → Prop} : (a ∈ setOf p) = p a := rfl
@[simp] theorem mem_setOf_eq {a : α} {p : α → Prop} : (a ∈ setOf p) = p a := rfl
@[simp] theorem mem_union (a : α) (s t : Set α) : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl
@[simp] theorem mem_univ (a : α) : a ∈ (univ : Set α) := trivial
@[simp] theorem mem_empty_iff_false (a : α) : a ∈ (∅ : Set α) ↔ False := Iff.rfl
@[simp] theorem mem_compl_iff (s : Set α) (a : α) : a ∈ Set.compl s ↔ ¬ a ∈ s := Iff.rfl

@[simp] theorem union_empty (s : Set α) : s ∪ ∅ = s :=
  ext fun _ => ⟨fun h => h.elim id False.elim, Or.inl⟩
@[simp] theorem empty_union (s : Set α) : ∅ ∪ s = s :=
  ext fun _ => ⟨fun h => h.elim False.elim id, Or.inr⟩
@[simp] theorem empty_subset (s : Set α) : ∅ ⊆ s := fun _ h => False.elim h
@[simp] theorem subset_univ (s : Set α) : s ⊆ univ := fun _ _ => trivial

theorem subset_def {s t : Set α} : (s ⊆ t) = ∀ a, a ∈ s → a ∈ t := rfl

theorem Subset.refl (s : Set α) : s ⊆ s := fun _ h => h

theorem Subset.trans {s t r : Set α} (h₁ : s ⊆ t) (h₂ : t ⊆ r) : s ⊆ r :=
  fun _ h => h₂ (h₁ h)

theorem union_subset {s t r : Set α} (hs : s ⊆ r) (ht : t ⊆ r) : s ∪ t ⊆ r :=
  fun _ h => Or.elim h (fun h => hs h) (fun h => ht h)

theorem subset_union_left {s t : Set α} : s ⊆ s ∪ t := fun _ h => Or.inl h

theorem subset_union_right {s t : Set α} : t ⊆ s ∪ t := fun _ h => Or.inr h

end Set

/-- Set-builder notation `{x | p x}` for predicate sets. -/
scoped macro (priority := low) "{" x:ident " | " p:term "}" : term =>
  `(ProofsLean.setOf fun $x => $p)

/-- Complement notation `sᶜ` for predicate sets. -/
scoped postfix:1024 "ᶜ" => ProofsLean.Set.compl

end ProofsLean
