module

public import Erdos944DiracK5

@[expose] public section

universe u

namespace Erdos944

open Erdos944

theorem erdos_944.variants.dirac_conjecture.k_eq_5 :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 5 1 :=
  Erdos944DiracK5.k_eq_5_proof

end Erdos944
