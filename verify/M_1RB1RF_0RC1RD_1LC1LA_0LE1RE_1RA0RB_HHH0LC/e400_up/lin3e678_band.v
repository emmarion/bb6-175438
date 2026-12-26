From L3 Require lin3e108_end lin3e15_cross lin3e15_ucls lin3e678_range lin3e9_inv lin3s7_blk.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3s7_blk lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque UKg lin3e9_unit.AP lin3b1_jump.LpN.
From L3 Require Import lin3e678_range.
Local Open Scope nat_scope.
Lemma separate_exact cl K :
 1<=K ->
 (startBand cl (S K)-endBand cl K =
   11*Z.of_nat K+118+Z.of_N (lin3e9_inv.kap K)-uD cl)%Z.
Proof.
 intro J. unfold startBand,endBand,RloG. rewrite (UKg_gen K J), LpN_S. lia.
Qed.
