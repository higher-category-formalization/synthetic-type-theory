import Semantics.Fibers

/-!
# Typed operations at the boundary of the tree interpretation

Ordinary functions act on typed subspaces. We can close a supported open
term under ordinary abstraction, and a supported base case under curried
J. External functions can act on all typed arguments. We compare J
with the restricted constant functions used by the raw evaluator.
-/

namespace RSTT.Semantics.Relative.Functions
open Ordinary Interpretation
noncomputable section

universe u v
variable {S : Signature} {T : Theory S} {M : Interpretation.{u} S} {G : Ground.{v}}
  {n m k l : Nat} {B : Base T n} {Γ : Ctx S n m}
  {ρ : M.Env n} {γ : Store M G m} {A : Ty S n m} {P : Ty S n (m+1)}
  {a : Tm S n m} {t : Tm S n (m+1)}

abbrev Space (ρ : M.Env n) (γ : Store M G m) (A : Ty S n m) (P : Ty S n (m+1)) :=
  (x : Fiber ρ γ A) → Fiber ρ (push γ x.val) P

def close (ok : M.Models T) (d : HasType B (Γ.snoc A) t P)
    (hd : Supported d) (w : Valid B Γ ρ γ) : Space ρ γ A P :=
  fun x => interpret ok d hd ⟨w.points, w.faces, w.ctx, x.property⟩

theorem beta (ok : M.Models T) (d : HasType B (Γ.snoc A) t P)
    (hd : Supported d) (w : Valid B Γ ρ γ)
    (x : member ρ γ A (term ρ γ a)) :
    (close ok d hd w (element x)).val = term ρ γ (t.sub (TSub.one a)) := by
  rw [term_sub, pullTerms_one]
  rfl

private theorem pi_congr {P Q : Value M G → Prop} {D E : Value M G → Value M G → Prop}
    (p : P = Q) (q : ∀ x, D x = E x) :
    ((x : Subtype P) → Subtype (D x.val)) = ((x : Subtype Q) → Subtype (E x.val)) := by
  rw [p, funext q]

theorem space_sub (ρ : M.Env n) (γ : Store M G l)
    (σ : TSub S n m l) (A : Ty S n m) (P : Ty S n (m+1)) :
    Space ρ γ (A.sub σ) (P.sub (TSub.lift σ)) = Space ρ (pullTerms ρ γ σ) A P := by
  have dom := funext (member_sub ρ γ σ A)
  have cod : ∀ x, member ρ (push γ x) (P.sub (TSub.lift σ)) =
      member ρ (push (pullTerms ρ γ σ) x) P := by
    intro x
    funext y
    rw [member_sub, pullTerms_lift]
  exact pi_congr (D := fun x => member ρ (push γ x) (P.sub (TSub.lift σ)))
    (E := fun x => member ρ (push (pullTerms ρ γ σ) x) P) dom cod

theorem space_ps (ρ : M.Env k) (γ : Store M G m)
    (σ : PSub S n k) (A : Ty S n m) (P : Ty S n (m+1)) :
    Space ρ γ (A.ps σ) (P.ps σ) = Space (M.pull ρ σ) γ A P := by
  have eq {l} (δ : Store M G l) (R : Ty S n l) := funext (member_ps ρ σ δ R)
  exact pi_congr (D := fun x => member ρ (push γ x) (P.ps σ))
    (E := fun x => member (M.pull ρ σ) (push γ x) P) (eq γ A) (fun x => eq _ _)

namespace Based

/-- Both domains and the final family of the curried eliminator. -/
structure SignatureAt (M : Interpretation S) (G : Ground) where
  endpoint : Value M G → Prop
  proof : Value M G → Value M G → Prop
  result : Value M G → Value M G → Value M G → Prop

abbrev SignatureAt.Fn (F : SignatureAt M G) :=
  (y : Subtype F.endpoint) → (q : Subtype (F.proof y.val)) → Subtype (F.result y.val q.val)

def signatureAt (ρ : M.Env n) (γ : Store M G m) (A : Ty S n m) (a : Tm S n m)
    (C : Ty S n (m+2)) : SignatureAt M G :=
  ⟨member ρ γ A,
    fun y => member ρ (push γ y) (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0)),
    fun y q => member ρ (push (push γ y) q) C⟩

variable {C : Ty S n (m+2)} {d : Tm S n m}

theorem atPath (b q : Tm S n m) :
    member ρ γ (C.atPath b q) = member ρ (push (push γ (term ρ γ b)) (term ρ γ q)) C := by
  funext z
  simp only [Ty.atPath, member_sub, pullTerms_lift, pullTerms_one]

private theorem collapse {y p : Value M G} (h : (signatureAt ρ γ A a C).proof y p) :
    y = term ρ γ a ∧ p = term ρ γ (.refl a) := by
  simp only [signatureAt, member, term, term_sub] at h
  exact ⟨h.2.1.symm, h.2.2⟩

/-- In the discrete interpretation, the result at each pair of arguments
has the base value. The obligation is its membership in C(y,p). -/
def eliminate (h : member ρ γ (C.atPath a (.refl a)) (term ρ γ d)) :
    (signatureAt ρ γ A a C).Fn := fun y q => by
  refine ⟨term ρ γ d, ?_⟩
  obtain ⟨e,r⟩ := collapse (C := C) (A := A) (a := a) (ρ := ρ) (γ := γ) q.property
  change member ρ (push (push γ y.val) q.val) C (term ρ γ d)
  rw [r, e, ← atPath]
  exact h

/-- Evaluate a tree function on typed inputs. This map need not be
surjective onto an arbitrary ordinary function space. -/
def read (z : Fiber ρ γ (Ty.jType A a C)) : (signatureAt ρ γ A a C).Fn :=
  fun y q => ⟨z.val.output.output, (z.property.2 _ y.property).2 _ q.property⟩

theorem read_eliminate (A : Ty S n m)
    (h : member ρ γ (C.atPath a (.refl a)) (term ρ γ d)) :
    read (A := A) ⟨term ρ γ (.j (Ty.jType A a C) d), j_member h⟩ =
      eliminate (A := A) h := by
  funext y p
  exact Subtype.ext rfl

/-- The supported base case determines the curried value. No semantic
choice is needed from a formation derivation for the outer Π. -/
def idElim (ok : M.Models T) (A : Ty S n m) (r : HasType B Γ d (C.atPath a (.refl a)))
    (hr : Supported r) (w : Valid B Γ ρ γ) : (signatureAt ρ γ A a C).Fn :=
  read (A := A) ⟨term ρ γ (.j (Ty.jType A a C) d), j_member (sound ok r hr w)⟩

theorem independent (ok : M.Models T) (A : Ty S n m)
    (r r' : HasType B Γ d (C.atPath a (.refl a)))
    (hr : Supported r) (hr' : Supported r') (w : Valid B Γ ρ γ) :
    idElim ok A r hr w = idElim ok A r' hr' w := rfl

def refl (h : member ρ γ A (term ρ γ a)) :
    Subtype ((signatureAt ρ γ A a C).proof (term ρ γ a)) := by
  refine ⟨term ρ γ (.refl a), ?_⟩
  simp only [signatureAt, member, term, term_sub, member_sub]
  exact ⟨h, rfl, rfl⟩

theorem beta (x : member ρ γ A (term ρ γ a))
    (h : member ρ γ (C.atPath a (.refl a)) (term ρ γ d)) :
    (eliminate (A := A) h (element x) (refl x)).val = term ρ γ d := rfl

private theorem cast_eq {F H : SignatureAt M G} (e : F = H) {f : F.Fn} {g : H.Fn}
    {v v' : Value M G} (eq : v = v') (l : ∀ y p, (f y p).val = v)
    (r : ∀ y p, (g y p).val = v') : cast (congrArg SignatureAt.Fn e) f = g := by
  cases e
  funext y p
  exact Subtype.ext ((l y p).trans (eq.trans (r y p).symm))

/-- The proof and motive predicates need agree only over typed
arguments. In particular we impose no equation on the fallback values. -/
structure Same (F H : SignatureAt M G) : Prop where
  endpoint : F.endpoint = H.endpoint
  proof : ∀ y, F.endpoint y → F.proof y = H.proof y
  result : ∀ y p, F.endpoint y → F.proof y p → F.result y p = H.result y p

def convert {F H : SignatureAt M G} (e : Same F H) (f : F.Fn) : H.Fn :=
  fun y q => by
    have hy : F.endpoint y.val := e.endpoint.symm ▸ y.property
    have hp : F.proof y.val q.val := (e.proof y.val hy).symm ▸ q.property
    have z := f ⟨y.val, hy⟩ ⟨q.val, hp⟩
    exact ⟨z.val, (e.result _ _ hy hp) ▸ z.property⟩

/-- A body comparison in the left context, as required by the ordinary
binder rules. All these inputs are judgments of Foundation. -/
theorem same_of_derivations {A' : Ty S n m} {a' : Tm S n m} {C' : Ty S n (m+2)}
    (ok : M.Models T) (w : Valid B Γ ρ γ)
    (s : TyEq B Γ A A') (x : TmEq B Γ a a' A)
    (u : TyEq B ((Γ.snoc A).snoc (.path (A.sub TSub.shift) (a.sub TSub.shift) (.var 0))) C C')
    (hs : Supported s) (hx : Supported x) (hu : Supported u) :
    Same (signatureAt ρ γ A a C) (signatureAt ρ γ A' a' C') := by
  have e : member ρ γ A = member ρ γ A' := sound ok s hs w
  have l := (sound ok x hx w).1
  refine ⟨e, ?_, ?_⟩
  · intro y _
    funext q
    have h : pullTerms ρ (push γ y) TSub.shift = γ := rfl
    simp only [signatureAt, member, member_sub, term_sub, h, e, l]
  · intro y q hy hq
    exact sound ok u hu (γ := push (push γ y) q) ⟨w.points, w.faces, ⟨w.ctx, hy⟩, hq⟩

theorem congr {A' : Ty S n m} {a' d' : Tm S n m} {C' : Ty S n (m+2)}
    (e : Same (signatureAt ρ γ A a C) (signatureAt ρ γ A' a' C'))
    (h : member ρ γ (C.atPath a (.refl a)) (term ρ γ d))
    (h' : member ρ γ (C'.atPath a' (.refl a')) (term ρ γ d'))
    (eq : term ρ γ d = term ρ γ d') :
    convert e (eliminate h) = eliminate (A := A') h' := by
  funext y p
  exact Subtype.ext eq

theorem sig_sub (ρ : M.Env n) (γ : Store M G l) (σ : TSub S n m l)
    (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) :
    signatureAt ρ γ (A.sub σ) (a.sub σ) (C.sub (TSub.lift (TSub.lift σ))) =
      signatureAt ρ (pullTerms ρ γ σ) A a C := by
  unfold signatureAt
  congr 1
  · exact funext (member_sub ρ γ σ A)
  · funext y q
    simp only [member, member_sub, term_sub, term]
    rfl
  · funext y q v
    rw [member_sub, pullTerms_lift, pullTerms_lift]

theorem sig_ps (ρ : M.Env k) (γ : Store M G m) (σ : PSub S n k)
    (A : Ty S n m) (a : Tm S n m) (C : Ty S n (m+2)) :
    signatureAt ρ γ (A.ps σ) (a.ps σ) (C.ps σ) =
      signatureAt (M.pull ρ σ) γ A a C := by
  unfold signatureAt
  congr 1
  · exact funext (member_ps ρ σ γ A)
  · funext y q
    simp only [member, member_sub, term_sub, term, member_ps, term_ps]
    rfl
  · funext y q v
    rw [member_ps]

theorem J_sub {γ : Store M G l} (σ : TSub S n m l) (A : Ty S n m)
    (h' : member ρ (pullTerms ρ γ σ) (C.atPath a (.refl a)) (term ρ (pullTerms ρ γ σ) d)) :
    cast (congrArg SignatureAt.Fn (sig_sub ρ γ σ A a C))
      (eliminate (d := d.sub σ) (by
        have e := Ty.atPath_sub C a (.refl a) σ
        rw [Tm.sub] at e
        rw [← e, member_sub, term_sub]
        exact h')) =
      eliminate (A := A) h' :=
  cast_eq (sig_sub ρ γ σ A a C) (term_sub ρ γ σ d) (fun _ _ => rfl) (fun _ _ => rfl)

theorem J_ps {ρ : M.Env k} (σ : PSub S n k) (A : Ty S n m)
    (h' : member (M.pull ρ σ) γ (C.atPath a (.refl a)) (term (M.pull ρ σ) γ d)) :
    cast (congrArg SignatureAt.Fn (sig_ps ρ γ σ A a C))
      (eliminate (d := d.ps σ) (by
        have e := Ty.atPath_ps C a (.refl a) σ
        rw [Tm.ps] at e
        rw [← e, member_ps, term_ps]
        exact h')) =
      eliminate (A := A) h' :=
  cast_eq (sig_ps ρ γ σ A a C) (term_ps ρ σ γ d) (fun _ _ => rfl) (fun _ _ => rfl)

end Based
end
end RSTT.Semantics.Relative.Functions
