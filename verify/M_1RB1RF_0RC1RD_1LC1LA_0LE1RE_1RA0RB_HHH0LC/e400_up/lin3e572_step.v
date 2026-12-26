From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e565_seed lin3e566_weight lin3e570_block lin3e572_short lin3e27_geo lin3e39_inst.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nextRow d f :=
 dP f=Pnx (dP d) /\ dlam f=lamNext (dlam d) /\ dkap f=kapLv (dlam d) (dkap d) (dP d).
Definition nextBase d r := childStart (dP d) (dlam d) (dkap d) r.
Definition rowGuard d r i n m p :=
 RegA (dP d) /\ spacing (dP d) p /\ p+6<=PEof (dP d) /\
 loneAdmission d r /\ shortGate d r /\
 (forall l,l<=m -> blockPaid d r l) /\ thirdDate m<=n /\ dvHeight (dP d) p+3<=i.
