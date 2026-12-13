# Measured 12×145 Shape0/1 compile-memory repair

Desktop 04:19:18 UTC reported both repaired sources at 24.20–24.25 GiB. The previous declaration-local subdivision was insufficient. This change preserves all literal data and each exact leaf proof but separates certificate data, owner proofs (5 leaves per module), slope proofs (5 leaves per module), and stripe proofs (16 leaves per module) into independent Lean compilation units. The data and leaf checks do not import the large packed Y/Z factors. Only the original assembly module imports those factors. This deliberately touches the two measured resource-deferred shapes, not already verified modules or the other still-running shapes. Every new module is registered in the root and every exported leaf receives an explicit axiom audit. No removed obligations, no relaxed memory guard, no claimed successful replay until actual strict verification.

[
  {
    "shape": "EvenSeeded12_145Shape0",
    "oldBlob": "a225e63649ed4a67c3dfd27237d286b444989cc0",
    "ownLeaves": 19,
    "slopeLeaves": 19,
    "stripeLeaves": 145,
    "independentLeafModules": 18
  },
  {
    "shape": "EvenSeeded12_145Shape1",
    "oldBlob": "eb4b8e8311194677753960355666e13ab6d88a97",
    "ownLeaves": 19,
    "slopeLeaves": 19,
    "stripeLeaves": 145,
    "independentLeafModules": 18
  }
]
