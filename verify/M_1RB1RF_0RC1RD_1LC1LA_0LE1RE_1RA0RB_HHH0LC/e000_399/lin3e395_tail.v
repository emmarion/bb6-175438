From L3 Require lin3e123_tg lin3e216_room lin3e395_band lin3e395_pieces lin3e395_start lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e137_cnt.cntA.
Local Opaque lin3e137_cnt.cntA.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e96_ind.Lres.
Local Opaque lin3e96_ind.nnL lin3e94_trunc.TrS.
From L3 Require Import lin3e123_tg lin3e395_start lin3e395_pieces lin3e395_band lin3e216_room lin3e93_sweep.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma cap_sweep p fb v :
 20000<=Z.of_nat p ->
 v<=initial_width 2 fb+12*Z.of_nat p+65544*p4 p+7 ->
 v<=p4 (p+9).
Proof.
 intros L A. pose proof (small_start fb).
 pose proof (linear_p4 p ltac:(lia)). assert (M:(20000<=p)%nat) by (apply Nat2Z.inj_le;exact L).
 pose proof (compare_p4 _ _ M).
 rewrite p4_addZ. change (p4 9) with 262144. lia.
Qed.
Local Open Scope nat_scope.
