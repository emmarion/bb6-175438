From L3 Require lin3e221_next lin3e224_class lin3e224_margin lin3e228_loop lin3e35_kap lin3e368_origin lin3e36_res lin3e36_resK lin3e83_law.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e36_res lin3e36_resK lin3e83_law lin3e221_next lin3e368_origin lin3e228_loop lin3e224_class lin3e224_margin.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma early_conditions :
 fitsK 6 (pairBase 6 false 6+18) /\ window 6 12 1 2.
Proof.
 change (pairBase 6 false 6+18) with 23.
 unfold fitsK,window,largeExp,margin,smallIndex,pK,PbK. change (i0K 6) with 5.
 pose proof (PZ 6 ltac:(lia)). pose proof (lZ 6 ltac:(lia)). lia.
Qed.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e137_cnt.cntA P0K PK.
