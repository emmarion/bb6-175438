From L3 Require lin3e203_parent lin3e216_room lin3e218_return lin3e221_next lin3e224_class lin3e224_margin lin3e36_res lin3e83_law lin3e92_inv lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e36_res lin3e203_parent lin3e216_room lin3e218_return lin3e83_law lin3e92_inv lin3e221_next.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e224_class lin3e224_margin lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma high_room n y : (p4 (depth n)<=3*Z.of_nat y)%Z -> 4100<=y.
Proof.
 intro Y. pose proof (compare_p4 7 (depth n) ltac:(unfold depth,sizeV;lia)) as H.
 change (16384<=p4 (depth n))%Z in H. lia.
Qed.
Lemma margin9 : margin 5 9 0.
Proof.
 unfold margin,smallIndex,pK.
 pose proof (PZ 5 ltac:(lia)). pose proof (lZ 5 ltac:(lia)). lia.
Qed.
Lemma exp9 : largeExp 5 9 0.
Proof. unfold largeExp. lia. Qed.
From Coq Require Import String.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Opaque lin3e221_place.gapAfter lin3e220_choice.countM lin3e220_choice.residueM lin3e221_moves.realGap lin3e220_choice.signedM lin3e222_child.afterChild lin3e35_kap.P0K lin3e213_pair.sizeM lin3e35_kap.PK depth lin3e222_child.above lin3e222_guard.childWidth lin3e137_cnt.cntA lin3e78_old.chk.
Local Opaque lin3e222_five.behind lin3e224_balance.upperBalance remT.
Definition d24 := balanced 5 (remT 5 9 2).
