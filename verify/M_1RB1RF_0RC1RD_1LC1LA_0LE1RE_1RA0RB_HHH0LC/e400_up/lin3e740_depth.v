From L3 Require lin3e20_zone lin3e714_train lin3e738_fund lin3e739_merge lin3e740_train.
From Coq Require Import Arith Lia ZArith NArith List.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e35_kap.P0K lin3e584_plan.altitude lin3e597_height.contactHeight lin3e476_step.reserve_at.
Local Open Scope nat_scope.
Local Opaque lin3e605_dispatch.inRange lin3e573_guard.nextHeight.
Import ListNotations.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e136_foldv.vsweepV lin3e608_fold.mass lin3e502_close.reserve_fits.
Local Open Scope nat_scope.
Local Opaque lin3e606_gate.LevelInv lin3e626_kind.suffix.
Local Open Scope nat_scope.
Local Transparent lin3e502_close.reserve_fits.
From L3 Require Import lin3e714_train lin3e740_train.
Local Open Scope nat_scope.
Local Transparent lin3e136_foldv.vsweepV.
From L3 Require Import lin3e739_merge lin3e738_fund.
Local Open Scope nat_scope.
Local Opaque atSuffix.
Lemma room_tail p :
 (1806025152<=Z.of_nat p<=1806025154)%Z ->
 trainRoom (PEof finalScale) atSuffix p.
Proof.
 intro B. pose proof last_size. pose proof saved_size.
 unfold trainRoom,limit,PEof,finalScale,Pnx. rewrite Nat.pow_2_r.
 repeat split;try lia;nia.
Qed.
