open import Function
open import Data.Product
open import Data.Unit
open import Data.Empty
open import Data.Nat
open import Data.List as List
open import Data.Fin
open import Relation.Binary.PropositionalEquality

module Formalisation where

variable
  X Y      : Set
  x y      : X
  xs ys zs : List X

-- 
data Insert {X : Set} : X → List X → List X → Set where
  zero :                  Insert x      ys  (x ∷ ys)
  suc  : Insert x ys zs → Insert x (y ∷ ys) (y ∷ zs)

-- insertExample : Insert 5 (1 ∷ 2 ∷ 3 ∷ []) (1 ∷ 2 ∷ 5 ∷ 3 ∷ [])
-- insertExample = suc (suc zero)

-- axiom
postulate
  funext : {A : Set} {B : A → Set} {f g : (x : A) → B x}
         → (∀ x → f x ≡ g x) → f ≡ g

module _
  (Fun Pred : Set) (arityF : Fun → ℕ) (arityP : Pred → ℕ)
  (rigid flexible : ℕ) where

  -- Fin : ℕ → Set
  -- Fin n : 0 ~ n-1 
  data Term : Set where
    rvar : Fin rigid                                 → Term
    fvar : Fin flexible                              → Term
    fun  : (fsym : Fun) → (Fin (arityF fsym) → Term) → Term

  data Atom : Set where
    prd  : (psym : Pred) → (Fin (arityP psym) → Term) → Atom
    eqn  : Term → Term                                → Atom

  data Conclusion : Set where
    definite : Atom → Conclusion
    goal     :        Conclusion

  Horn : Set
  Horn = List Atom × Conclusion

  variable
    a a'         : Atom
    c d          : Conclusion
    p p' q q' r  : List Atom
    s s' t t'    : Term
    A            : Term → Atom   -- A[l] ≡ A l

  Sub : Set
  Sub = Fin flexible → Term

  -- Fin n : 0 ~ n-1 
  -- ts : Fin (arityF fsym) → Term
  -- x  : Fin (arityF fsym)
  subT : Sub → Term → Term
  subT σ (rvar x)      = rvar x
  subT σ (fvar x)      = σ x
  subT σ (fun fsym ts) = fun fsym (λ x → subT σ (ts x))

  -- Fin n : 0 ~ n-1 
  -- ts : Fin (arityP psym) → Term
  -- x  : Fin (arityP psym)
  subA : Sub → Atom → Atom
  subA σ (prd psym ts) = prd psym λ x → subT σ (ts x)
  subA σ (eqn x    y ) = eqn (subT σ x) (subT σ y)

  subC : Sub → Conclusion → Conclusion
  subC σ (definite x) = definite (subA σ x)
  subC σ goal         = goal
  
  data HVCC : Horn → Set where
    -- elim clause
    res    : HVCC (p , definite a)
           → HVCC (q , c)
           → Insert a' q' q
           → (σ : Sub) → subA σ a ≡ subA σ a'
           → r ≡ List.map (subA σ) p ++ List.map (subA σ) q'
           → d ≡ subC σ c
           → HVCC (r , d)
    sup·l  : HVCC (p , definite (eqn s t)) 
           → HVCC (q , c)
           → Insert (A s') q' q
           → (σ : Sub) → subT σ s ≡ subT σ s'
           → r ≡ subA σ (A t) ∷ List.map (subA σ) p ++ List.map (subA σ) q'
           → d ≡ subC σ c
           → HVCC (r , d)
    sup·r  : HVCC (p , definite (eqn s t))
           → HVCC (q , definite (A s'))
           → (σ : Sub) → subT σ s ≡ subT σ s'
           → r ≡ List.map (subA σ) p ++ List.map (subA σ) q
           → d ≡ subC σ (definite (A t))
           → HVCC (r , d)
    
    -- elim atom
    fac    : HVCC (q , c)   -- q ≡ insert a (insert a' p') q
           → Insert a  p  q
           → Insert a' p' p
           → (σ : Sub) → subA σ a ≡ subA σ a'
           → r ≡ List.map (subA σ) (a' ∷ p') 
           → d ≡ subC σ c
           → HVCC (r , d)
    eq·res : HVCC (p , c)
           → Insert (eqn s t) p' p
           → (σ : Sub) → subT σ s ≡ subT σ t
           → r ≡ List.map (subA σ) p'
           → d ≡ subC σ c
           → HVCC (r , d)

    -- axiom
    eq·sym : HVCC (p , definite (eqn s t))
           → HVCC (p , definite (eqn t s))

  record Structure : Set₁ where
    field
      D    : Set
      funI : (f : Fun)  → (Fin (arityF f) → D) → D
      prdI : (p : Pred) → (Fin (arityP p) → D) → Set

  module Semantics (M  : Structure)
                   (ρr : Fin rigid    → Structure.D M)
                    where
    open Structure M

    -- Fin n : 0 ~ n-1 
    -- ts : Fin (arityF fsym) → Term
    -- i  : Fin (arityF fsym)
    ⟦_⟧T : Term → (Fin flexible → D) → D
    ⟦ rvar x      ⟧T ρf = ρr x
    ⟦ fvar x      ⟧T ρf = ρf x
    ⟦ fun fsym ts ⟧T ρf = funI fsym (λ i → ⟦ ts i ⟧T ρf)

    ⟦_⟧A : Atom → (Fin flexible → D) → Set
    ⟦ prd psym ts ⟧A ρf = prdI psym (λ i → ⟦ ts i ⟧T ρf)
    ⟦ eqn x    y  ⟧A ρf = x ≡ y

    ⟦_⟧LA : List Atom → (Fin flexible → D) → Set
    ⟦ []    ⟧LA ρf = ⊤
    ⟦ a ∷ p ⟧LA ρf = ⟦ a ⟧A ρf × ⟦ p ⟧LA ρf
    
    -- split ++ from ⟦ p ++ q ⟧LA ρf
    split-++ : (p q : List Atom) → (ρf : Fin flexible → D) → ⟦ p ++ q ⟧LA ρf → ⟦ p ⟧LA ρf × ⟦ q ⟧LA ρf
    split-++ []      q ρf ⟦p++q⟧ = tt , ⟦p++q⟧
    split-++ (x ∷ p) q ρf (⟦x⟧ , ⟦p++q⟧) with split-++ p q ρf ⟦p++q⟧
    ...                                 | ⟦p⟧ , ⟦q⟧ = (⟦x⟧ , ⟦p⟧) , ⟦q⟧
    
    ⟦_⟧C : Conclusion → (Fin flexible → D) → Set
    ⟦ definite a ⟧C ρf = ⟦ a ⟧A ρf
    ⟦ goal       ⟧C ρf = ⊥
    
    ⟦_⟧H : Horn → (Fin flexible → D) → Set
    ⟦ p , c ⟧H ρf = ⟦ p ⟧LA ρf → ⟦ c ⟧C ρf

    -- instantiation
    -- λi → ⟦σi⟧T ρf
    inst : (ρf : Fin flexible → D) → (σ : Fin flexible → Term) → Fin flexible → D
    inst ρf σ = λ i → ⟦ σ i ⟧T ρf

    -- ⟦ σ t ⟧
    -- ⟦_⟧T ρf : .... → ... "D"
    -- i : Fin flexible
    subT-lemma : (σ : Sub) → (ρf : Fin flexible → D) → (t : Term) 
               → ⟦ subT σ t ⟧T ρf ≡ ⟦ t ⟧T (inst ρf σ)
    subT-lemma σ ρf (rvar x)      = refl
    subT-lemma σ ρf (fvar x)      = refl
    subT-lemma σ ρf (fun fsym ts) = cong (funI fsym) (funext λ i → subT-lemma σ ρf (ts i))

    -- ⟦ σ a ⟧
    subA-lemma : (σ : Sub) → a' ≡ subA σ a → (ρf : Fin flexible → D) 
               → ⟦ a ⟧A (inst ρf σ) → ⟦ a' ⟧A ρf
    subA-lemma {a = prd psym ts}            σ eq ρf ⟦ts₁⟧ = let
                                                              ⟦a'⟧Aρf≡prdI = cong (λ e → (⟦ e ⟧A ρf)) eq
                                                              prdI        = subst (prdI psym) (sym (funext λ i → subT-lemma σ ρf (ts i))) ⟦ts₁⟧
                                                            in
                                                              subst id (sym ⟦a'⟧Aρf≡prdI) prdI
    subA-lemma {a' = eqn w x} {a = eqn y z} σ eq ρf ⟦y≡z⟧ = let
                                                              w≡x∘≡∘subTσy≡subTσz = cong (λ e → (⟦ e ⟧A ρf)) eq 
                                                              subTσy≡subTσz       = cong (subT σ) ⟦y≡z⟧
                                                            in 
                                                              subst id (sym w≡x∘≡∘subTσy≡subTσz) subTσy≡subTσz

    -- injective?
    remove-subT : {t t' : Term} (σ : Sub) → subT σ t ≡ subT σ t' 
                → t ≡ t'
    remove-subT σ σt≡σt' = {!   !}

    -- ⟦ σ a ⟧ backword
    subA-lemma⁻ : (σ : Sub) → a' ≡ subA σ a → (ρf : Fin flexible → D)
                → ⟦ a' ⟧A ρf → ⟦ a ⟧A (inst ρf σ)
    subA-lemma⁻ {a = prd psym ts}               σ eq ρf ⟦a'⟧ = let
                                                                    prdIpsymsubT→goal = subst (prdI psym) (funext λ i → subT-lemma σ ρf (ts i))
                                                                    prdIpsymsubT      = subst id (cong (λ e → (⟦ e ⟧A ρf)) eq) ⟦a'⟧
                                                                  in 
                                                                    prdIpsymsubT→goal prdIpsymsubT
    subA-lemma⁻ {a' = eqn w x} {a = eqn y z}    σ eq ρf ⟦w≡x⟧ = remove-subT σ (subst id (cong (λ e → (⟦ e ⟧A ρf)) eq) ⟦w≡x⟧) 
    -- goal:
    --  y≡z
    -- context:
    --  w≡x∘≡∘subTσy≡subTσz
    --  w≡x
    -- injective?
  
    unifyT-lemma : (σ : Sub) → subT σ t ≡ subT σ t' → (ρf : Fin flexible → D)
                 → ⟦ t ⟧T (inst ρf σ) ≡ ⟦ t' ⟧T (inst ρf σ)
    unifyT-lemma {t} {t'} σ σt≡σt' ρf = let 
                                           ⟦σt⟧≡⟦σt'⟧     = cong (λ e → (⟦ e ⟧T ρf)) σt≡σt'
                                           ⟦σt⟧≡⟦t⟧inst   = subT-lemma σ ρf t
                                           ⟦σt'⟧≡⟦t'⟧inst = subT-lemma σ ρf t'
                                        in
                                           trans (trans (sym ⟦σt⟧≡⟦t⟧inst) ⟦σt⟧≡⟦σt'⟧) ⟦σt'⟧≡⟦t'⟧inst
                                           
    -- injective?
    remove-inst-eqn : (σ : Sub) → (ρf : Fin flexible → D) → ⟦ t ⟧T (inst ρf σ) ≡ ⟦ t' ⟧T (inst ρf σ) 
                → t ≡ t'
    remove-inst-eqn {t} {t'} σ ρf eq = {!   !}
    
    remove-uncurry-prd : {psym psym' : Pred} {ts : Fin (arityP psym) → Term} {ts' : Fin (arityP psym') → Term} → prd psym ts ≡ prd psym' ts' → (psym , ts) ≡ (psym' , ts')
    remove-uncurry-prd eq = {!  !}
    
    -- Σ[]
    unifyA-lemma : (σ : Sub) → subA σ a ≡ subA σ a' → (ρf : Fin flexible → D)
                 → ⟦ a ⟧A (inst ρf σ) → ⟦ a' ⟧A (inst ρf σ)
    unifyA-lemma {a = prd psym ts} {a' = prd psym₁ ts₁} σ σa≡σa' ρf ⟦a⟧inst = let
                                                                                psym≡psym₁ = cong proj₁ (remove-uncurry-prd σa≡σa')
                                                                              in
                                                                                subst {A = Σ[ P ∈ Pred ] (Fin (arityP P) → D)} (uncurry prdI) {! proj₂ σa≡σa' !} ⟦a⟧inst
    unifyA-lemma {a = eqn x x₁} {a' = eqn x₂ x₃}        σ σa≡σa' ρf ⟦x≡x₁⟧ = let 
                                                                                ⟦σx₂⟧≡⟦σx₃⟧ = subst id (cong (λ e → ⟦ e ⟧A ρf) σa≡σa') (cong (subT σ) ⟦x≡x₁⟧)
                                                                              in
                                                                                remove-inst-eqn σ ρf (unifyT-lemma {x₂} {x₃} σ ⟦σx₂⟧≡⟦σx₃⟧ ρf)
    
    remove-definite : definite a' ≡ definite a → a' ≡ a
    remove-definite refl = refl

    -- d ≡ subC σ c
    -- ⟦subC σ c⟧C ρf == ⟦c⟧C (λ i → ⟦σi⟧T ρf), why?
    -- ⟦d⟧∁ ρf
    -- i  : Fin flexible
    -- σ  : Fin flexible → Term
    -- ρf : Fin flexible → D
    subC-lemma : (σ : Sub) → d ≡ subC σ c → (ρf : Fin flexible → D) → ⟦ c ⟧C (inst ρf σ) → ⟦ d ⟧C ρf
    subC-lemma {d = definite a'} {c = definite a} σ eq ρf ⟦a⟧ = subA-lemma σ (remove-definite eq) ρf ⟦a⟧
    subC-lemma {c = goal}                         σ eq ρf ()
    
    Insert-⟦⟧LA : {a : Atom} → {p q : List Atom} → (ρf : Fin flexible → D) → Insert a p q → ⟦ a ⟧A ρf → ⟦ p ⟧LA ρf → ⟦ q ⟧LA ρf
    Insert-⟦⟧LA ρf zero      ⟦a⟧ ⟦p⟧ = ⟦a⟧ , ⟦p⟧
    Insert-⟦⟧LA ρf (suc ins) ⟦a⟧ ⟦p⟧ = proj₁ ⟦p⟧ , Insert-⟦⟧LA ρf ins ⟦a⟧ (proj₂ ⟦p⟧)
    
    -- why {a = x'} is need ?
    subLA-lemma : (σ : Sub) → (ρf : Fin flexible → D) → ⟦ List.map (subA σ) p ⟧LA ρf → ⟦ p ⟧LA (inst ρf σ)
    subLA-lemma {[]}      σ ρf ⟦[]⟧ = ⟦[]⟧
    subLA-lemma {x' ∷ p'} σ ρf ⟦σp⟧ = subA-lemma⁻ {a = x'} σ refl ρf (proj₁ ⟦σp⟧) , subLA-lemma σ ρf (proj₂ ⟦σp⟧)
    
    -- A: Term → Atom
    -- t: Term
    -- A (σ t)
    -- σ (A t)
    A-SubT : (A : Term → Atom) (t : Term) (σ : Sub) → A (subT σ t) ≡ subA σ (A t)
    A-SubT A (rvar x)     σ = {!   !}
    A-SubT A (fvar x)     σ = {!   !}
    A-SubT A (fun fsym x) σ = {!   !}
    
    toAgda : HVCC (p , c) → (ρf : Fin flexible → D) → ⟦ p , c ⟧H ρf
    toAgda (res    p→a   a'∧q→c  ins        σ σa≡σa' refl     σc)  ρf = λ ⟦p⟧ → subC-lemma σ σc ρf (
                                                                                                      let 
                                                                                                          ⟦t2⟧     = toAgda a'∧q→c (inst ρf σ)
                                                                                                          ⟦σa⟧ = (toAgda p→a (inst ρf σ)) (subLA-lemma σ ρf (proj₁ (split-++ _ _ ρf ⟦p⟧)))
                                                                                                          ⟦q'⟧     = (subLA-lemma σ ρf (proj₂ (split-++ _ _ ρf ⟦p⟧)))
                                                                                                      in
                                                                                                          ⟦t2⟧ (Insert-⟦⟧LA (inst ρf σ) ins (unifyA-lemma σ σa≡σa' ρf ⟦σa⟧) ⟦q'⟧)
                                                                                                  )
    toAgda (sup·l  {p = p} {q' = q'} p→s=t as'∧q→c ins        σ σs≡σs' σat∧σp∧σq σc)  ρf = λ ⟦p⟧ → subC-lemma σ σc ρf (
                                                                                                      let 
                                                                                                          ⟦t1⟧ = toAgda p→s=t   (inst ρf σ)
                                                                                                          ⟦t2⟧ = toAgda as'∧q→c (inst ρf σ)
                                                                                                          -- subA σ At ≡ subA σ At
                                                                                                          ⟦at⟧ = subA-lemma⁻ σ refl ρf (proj₁ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σat∧σp∧σq) ⟦p⟧))
                                                                                                          ⟦p₁⟧ = subLA-lemma σ ρf (proj₁ (split-++ (List.map (subA σ) p) (List.map (subA σ) q') ρf (proj₂ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σat∧σp∧σq) ⟦p⟧))))
                                                                                                          ⟦q'⟧ = subLA-lemma σ ρf (proj₂ (split-++ (List.map (subA σ) p) (List.map (subA σ) q') ρf (proj₂ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σat∧σp∧σq) ⟦p⟧))))
                                                                                                      in
                                                                                                          -- A : Term ­→ Atom
                                                                                                          {!⟦t2⟧ (Insert-⟦⟧LA (inst ρf σ) ins (subst (λ e → ⟦ _ e ⟧A (inst ρf σ)) (sym (⟦t1⟧ ⟦p₁⟧)) ⟦at⟧) ⟦q'⟧) !}
                                                                                                                      )
    toAgda (sup·r {p = p} {q = q} {A = A} {s'} p→s=t q→as'              σ σs≡σs' σp∧σq     σat) ρf = λ ⟦p'⟧ → subC-lemma σ σat ρf (
                                                                                                      let
                                                                                                          ⟦t1⟧      = toAgda p→s=t   (inst ρf σ)
                                                                                                          ⟦t2⟧      = toAgda q→as'   (inst ρf σ)
                                                                                                          ⟦p⟧       = subLA-lemma σ ρf (proj₁ (split-++ (List.map (subA σ) p) (List.map (subA σ) q) ρf (subst id (cong (λ e → ⟦ e ⟧LA ρf) σp∧σq) ⟦p'⟧)))
                                                                                                          ⟦q⟧       = subLA-lemma σ ρf (proj₂ (split-++ (List.map (subA σ) p) (List.map (subA σ) q) ρf (subst id (cong (λ e → ⟦ e ⟧LA ρf) σp∧σq) ⟦p'⟧)))
                                                                                                          σs'≡σt    = trans (sym σs≡σs') (cong (subT σ) (⟦t1⟧ ⟦p⟧))
                                                                                                          Aσ-≡σA-   = λ x → A-SubT A x σ 
                                                                                                          σAs'≡σAt  = trans (trans (sym (Aσ-≡σA- s')) (cong A σs'≡σt)) (Aσ-≡σA- _)
                                                                                                      in
                                                                                                          unifyA-lemma σ σAs'≡σAt ρf (⟦t2⟧ ⟦q⟧)
                                                                                                                                  )
    toAgda (fac   {a = a} {a' = a'} a∧a'∧p'→c      insa insa' σ σa≡σa' σa'∧σp'     σc)  ρf = λ ⟦p⟧ → subC-lemma σ σc ρf (
                                                                                                      let
                                                                                                          ⟦t⟧  = toAgda a∧a'∧p'→c  (inst ρf σ)
                                                                                                          -- subA σ a ≡ subA σ a
                                                                                                          ⟦a⟧  = subA-lemma⁻ σ refl ρf (subst id (sym (cong (λ e → ⟦ e ⟧A ρf) σa≡σa')) (proj₁ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σa'∧σp') ⟦p⟧)))
                                                                                                          -- subA σ a' ≡ subA σ a'
                                                                                                          ⟦a'⟧ = subA-lemma⁻ σ refl ρf (proj₁ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σa'∧σp') ⟦p⟧))
                                                                                                          ⟦p'⟧ = subLA-lemma σ ρf  (proj₂ (subst id (cong (λ e → ⟦ e ⟧LA ρf) σa'∧σp') ⟦p⟧))
                                                                                                      in
                                                                                                          {!⟦t⟧ (Insert-⟦⟧LA (inst ρf σ) insa ⟦a⟧ (Insert-⟦⟧LA (inst ρf σ) insa' ⟦a'⟧ ⟦p'⟧))!}
                                                                                                      )
    toAgda (eq·res {s = s} {t = t} s=t∧p→c       ins        σ σs≡σt  σp        σc)  ρf = λ ⟦p⟧ → subC-lemma σ σc ρf (
                                                                                                      let
                                                                                                          ⟦t⟧ = toAgda s=t∧p→c (inst ρf σ)
                                                                                                          ⟦p'⟧ = (subLA-lemma σ ρf (subst id (cong (λ e → ⟦ e ⟧LA ρf) σp) ⟦p⟧))
                                                                                                          s≡t = (remove-inst-eqn σ ρf (unifyT-lemma {s} {t} σ σs≡σt ρf))
                                                                                                      in
                                                                                                          ⟦t⟧ (Insert-⟦⟧LA (inst ρf σ) ins s≡t ⟦p'⟧)
                                                                                                    )
    toAgda (eq·sym p→s=t                                         )  ρf = sym ∘ toAgda p→s=t ρf