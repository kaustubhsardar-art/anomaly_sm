import EmergentPhysics

open EmergentPhysics

def main : IO Unit := do
  IO.println s!"U(1)^3        : {u1Cubed generation}"
  IO.println s!"grav^2 U(1)   : {gravU1 generation}"
  IO.println s!"SU(3)^2 U(1)  : {su3sqU1 generation}"
  IO.println s!"SU(2)^2 U(1)  : {su2sqU1 generation}"
  IO.println s!"SU(3)^3       : {su3Cubed generation}"
  IO.println s!"SU(2) doublets: {doublets generation} (even)"
