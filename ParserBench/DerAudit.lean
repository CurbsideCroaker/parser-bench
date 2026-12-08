import ParserBench.Der

/-! Axiom audit: each main theorem must depend only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). `sorryAx` or `Lean.ofReduceBool`
here would mean an unfinished proof or a trusted-compiler shortcut. -/

open ParserBench.Der

#print axioms parse_sound
#print axioms parse_encode
#print axioms encode_injective
#print axioms non_malleable
#print axioms parse_consumed
#print axioms rejects_indefinite
#print axioms rejects_long_form_for_short
#print axioms rejects_leading_zero
#print axioms rejects_high_tag
#print axioms rejects_short_contents
