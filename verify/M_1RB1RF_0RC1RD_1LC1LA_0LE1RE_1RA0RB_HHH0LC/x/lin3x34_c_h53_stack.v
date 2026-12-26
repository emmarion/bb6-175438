From L3 Require lin3e583_block lin3x17_row lin3x34_c_h50_bridge.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_block.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma rect_paidN e W x U K m : lin3x17_row.rowRect e W x U K -> 8+4*m<=U -> 4+2*m<=K ->
 forall i, i<=m -> routePaid e (x 0) i.
Proof. intros R HU HK i Hi. exact (lin3x34_c_h50_bridge.rect_paid e W x U K R i ltac:(lia) ltac:(lia)). Qed.
