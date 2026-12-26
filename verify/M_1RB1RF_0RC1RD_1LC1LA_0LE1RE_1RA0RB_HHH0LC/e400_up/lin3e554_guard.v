From L3 Require lin3e15_inst lin3e34_tr lin3e39_inst lin3e40_l3 lin3e503_direct lin3e514_deficit lin3e522_exact lin3e522_land lin3e524_pass lin3e525_pass lin3e525_tick lin3e530_ledger lin3e550_gain lin3e554_source lin3k_phi.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e40_l3 lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e554_source lin3e525_pass lin3e522_exact lin3e522_land lin3e524_pass lin3e503_direct lin3e15_inst.
Local Open Scope Z_scope.
Definition upperValue ka u j := passAt lam3 (kap3K ka) (initialUpper ka) u j.
Definition upperBand ka r := lo3K ka<=r<=M3K ka.
Definition upperTests ka u :=
 (forall j, (j<u/2)%nat -> upperBand ka (upperValue ka (u-1) j)) /\
 (forall j, (j<=u/2)%nat -> let v:=upperValue ka u j in
    upperBand ka v /\ upper_land (upstairs ka) (Z.to_N v)).
Definition mergeUpper ka u :=
 merge_test (upstairs ka) (D03K ka) (upperValue ka u (u/2)).
Lemma test_equiv P lo M r rs :
 (4<=P)%nat ->
 (tested (ucz3 lin3k_phi.pA) P lo M r rs <-> allowedG P lo M r rs).
Proof.
 intro H. split;[|exact (higher_tested _ _ _ _ _ H)].
 intros [B C]. split;[exact B|].
 eapply Forall_impl;[|exact C]. intros x [A L].
 exact (conj A (proj1 (upper_land_iff _ _ H) L)).
Qed.
Lemma upper_scan ka u P :
 newL P (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u)=
 ledger lam3 (kap3K ka) (initialUpper ka) (S u) (S (u/2)).
Proof.
 apply rewrite_ledger;[exact (proj1 high_scale)|pose proof (Nat.Div0.mul_div_le u 2);lia].
Qed.
Theorem scan_tests ka u :
 allowedG (upstairs ka) (lo3K ka) (M3K ka)
    (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u) <->
 upperTests ka u.
Proof.
 unfold allowedG. rewrite upper_scan. unfold upperList,ledger,tagged,upperTests,upperValue,upperBand.
 rewrite !Forall_map,!Forall_forall. replace (S u-1)%nat with u by lia.
 split;intros [A B];split;intros j J.
 - apply A. apply in_seq;lia.
 - apply B. apply in_seq;lia.
 - apply A. apply in_seq in J;lia.
 - apply B. apply in_seq in J;lia.
Qed.
Local Transparent lastPaid.
Theorem upper_merge_test ka u :
 merge_test (upstairs ka) (D03K ka)
   (lastPaid (upstairs ka) (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u)) <->
 mergeUpper ka u.
Proof.
 unfold lastPaid,upperList,mergeUpper,upperValue.
 rewrite last_ledger by (try exact (proj1 high_scale);pose proof (Nat.Div0.mul_div_le u 2);lia).
 reflexivity.
Qed.
