import Ground
#check Ground.stars
#check Ground.layersProved
#check Ground.l12
#check Ground.plusProved
#check Ground.explicitProved
#check Ground.minusProved
#print axioms Ground.stars
#print axioms Ground.l12
#print axioms Ground.layersProved
#print axioms Ground.plusProved
#print axioms Ground.explicitProved
#print axioms Ground.minusProved

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Ground.l12, ``Ground.stars, ``Ground.layersProved, ``Ground.plusProved,
      ``Ground.explicitProved, ``Ground.minusProved] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
