From L3 Require lin3e15_ucls lin3e34_tr lin3e41_tow lin3e503_direct lin3e525_pass lin3e525_tick lin3e530_ledger lin3e537_cross lin3e552_max.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e41_tow lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR.
From L3 Require Import lin3e537_cross lin3e552_max.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e525_pass lin3e503_direct lin3e15_ucls.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e34_tr lin3e552_max lin3e537_cross.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e537_cross lin3e552_max lin3e525_pass.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition fundedScan d r rs :=
 budgeted d r rs /\ merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs).
Lemma individual_land d v :
 loneAdmission d v -> (dlo d<=v<=dM d)%Z /\ lin3e15_ucls.LandG (dcl d) (dP d) (Z.to_N v).
Proof.
 intros [[_ [_ [_ B]]] _]. change (newL (dP d) v []) with [v] in B.
 exact (Forall_inv B).
Qed.
Local Transparent lastPaid.
Theorem scan_ledger d l c r h m :
 (2<=l)%Z -> m<=h ->
 (forall j,j<m -> (dlo d<=passAt l c r (h-1) j<=dM d)%Z) ->
 (forall j,j<=m -> loneAdmission d (passAt l c r h j)) ->
 fundedScan d (inputAt l c r h) (ledger l c r h m).
Proof.
 intros L M B F. destruct (F m (le_n _)) as [[D [H _]] A].
 split.
 - split;[exact D|]. split;[exact H|].
   unfold tested. rewrite rewrite_ledger by assumption.
   unfold ledger,tagged. rewrite !Forall_map,!Forall_forall.
   replace (S h-1) with h by lia. split;intros j J;apply in_seq in J.
   + apply B;lia.
   + apply individual_land. apply F;lia.
 - unfold lastPaid. rewrite last_ledger by assumption. exact A.
Qed.
Theorem scan_final d l c r h m :
 (2<=l)%Z -> m<=h ->
 budgeted d (inputAt l c r h) (ledger l c r h m) ->
 (passAt l c r h m<=dM d)%Z.
Proof.
 intros L M B. pose proof (last_bounded _ _ _ B) as A.
 rewrite last_ledger in A by assumption. exact A.
Qed.
