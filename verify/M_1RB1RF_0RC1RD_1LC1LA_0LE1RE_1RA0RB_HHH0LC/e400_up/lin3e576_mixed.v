From L3 Require lin3e229_hit lin3e273_local lin3e41_tow lin3e570_row lin3e570_slots lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e41_tow lin3e570_row lin3e570_slots lin3e273_local lin3e93_sweep.
Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Definition allows d x g :=
 exists f,LvD f /\ dP f=dP d /\ dlam f=dlam d /\ dkap f=dkap d /\
    dcl f=dcl d /\ dlo f=dlo d /\ dM f=dM d /\ dD0 f=dD0 d /\ lin3e273_local.landing f x g.
Definition combinedGate d r :=
 (forall h,1<=h<=4 -> rowFund d r h) /\
 allows d (rowPrice d r 4) (feeAt d r 1) /\
 (4*hitValue (dP d) (rowPrice d r 4) (Z.of_N (feeAt d r 1))<=p4 (2*S (dP d)+2))%Z.
Local Transparent lin3e257_gate.outR.
