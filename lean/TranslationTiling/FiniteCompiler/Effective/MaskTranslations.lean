import TranslationTiling.Compiler.EffectiveLattice

namespace TranslationTiling.FiniteCompiler.Packed
open Compiler Compiler.Effective

def shiftCyclicMask (d : Plane) (F : CyclicTile) : CyclicTile :=
  F.map fun f => (f.1+d,f.2)

end TranslationTiling.FiniteCompiler.Packed
