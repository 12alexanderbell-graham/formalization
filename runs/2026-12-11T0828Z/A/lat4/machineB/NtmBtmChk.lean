import Machine4.NtmBtm
import Machine4.BIface

/-! Writer N: the primed theorem has exactly the type of the stub `Machine4.ntm_to_btm`. -/

namespace Machine4

example : type_of% @ntm_to_btm' = type_of% @ntm_to_btm := rfl

example {Γ : Type} [Fintype Γ] (M : NTM Γ) :
    ∃ (Γ' : Type) (_ : Fintype Γ') (M' : BTM Γ') (a : ℕ), ∀ w : List ReaderLat4B.Sym,
      ReaderLat4B.Sym.blank ∉ w → ∀ N : ℕ, M.haltsWithin (bEnc w) N M.initCfg →
        ∀ T : ℕ, a * (N + w.length + 1) ^ 2 ≤ T →
          M'.haltsBy w T M'.initCfg ∧
          ∀ (O : ReaderLat4B.StatelessOracle) (out : Bool),
            M'.pOut w O.acc out T M'.initCfg = M.outProb (oA O) (bEnc w) out := ntm_to_btm' M

#print axioms ntm_to_btm'

end Machine4
