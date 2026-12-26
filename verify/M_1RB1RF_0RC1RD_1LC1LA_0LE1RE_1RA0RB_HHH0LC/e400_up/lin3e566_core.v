From L3 Require lin3e39_inst lin3e39_link lin3e41_fin lin3e41_tow lin3e437_six lin3e530_ledger lin3e549_fee lin3e549_field lin3e549_four lin3e550_gain lin3e554_source lin3e562_fields lin3e562_history lin3e563_numeric lin3e565_pass lin3e565_seed lin3e566_stream.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e530_ledger lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_fee lin3e549_field lin3e549_four lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
From L3 Require Import lin3e437_six.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque inputAt.
From L3 Require Import lin3e554_source.
Local Open Scope Z_scope.
Local Transparent inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue.
From L3 Require Import lin3e562_history lin3e562_fields.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue.
From L3 Require Import lin3e563_numeric.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_pass lin3e565_seed lin3e549_fee lin3e549_field lin3e566_stream lin3e39_link lin3e549_four.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Definition coreAt k h := rowCore (secondD k) (initialUpper k) h.
Definition localDate h := (5+4*h)%nat.
Local Transparent lastAt.
Definition lastTerm l c r u := passAt l c r u (u/2).
Lemma diagonal l c r h : 2<=l ->
 let x:=passAt l c r (4+4*h) (1+2*h) in let u:=localDate h in
 lastTerm l c r u=reG l c x /\ lastTerm l c r (S u)=rbG l c x /\
 lastTerm l c r (S (S u))=rcG l c x /\ lastTerm l c r (u+3)=rdG l c x.
Proof.
 intros L x u. set (q:=(4+4*h)%nat). set (j:=(1+2*h)%nat).
 destruct (cycle_payments l c r L q j
     ltac:(unfold q,j;lia)) as (A & B & C & X & _).
 assert (U:(u mod 4=1)%nat) by (symmetry;apply (Nat.mod_unique _ _ (1+h));unfold u,localDate;lia).
 destruct (slot_offsets u U) as (D & E & F).
 assert (T:(u/2=S j)%nat) by
   (symmetry;apply (Nat.div_unique _ _ _ 1);unfold u,localDate,j;lia).
 unfold lastTerm. replace (u+3)%nat with (S (S (S u))) by lia. rewrite <-D,<-E,<-F,T.
 exact (conj A (conj B (conj C X))).
Qed.
Theorem pay_cycle k h :
 let x:=coreAt k h in let u:=localDate h in let l:=lam3 in let c:=kap3K k in
 lastAt k u=reG l c x /\ lastAt k (S u)=rbG l c x /\
 lastAt k (S (S u))=rcG l c x /\ lastAt k (u+3)=rdG l c x.
Proof.
 unfold coreAt,rowCore,cycleCore. change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T. exact (diagonal lam3 (kap3K k) (initialUpper k) h (proj1 high_scale)).
Qed.
Lemma gap_cycle k h :
 nextGap k (localDate h)=rowGap (secondD k) (initialUpper k) h.
Proof.
 destruct (pay_cycle k h) as (_ & B & C & X).
 unfold nextGap,askingFee. rewrite B,C,X. unfold rowGap,paidGap,fromRow,trainAt.
 change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T. reflexivity.
Qed.
Lemma flow_cycle k h G :
 childFlow k (localDate h) G=toRow (secondD k) (coreAt k h) G.
Proof.
 destruct (pay_cycle k h) as (A & B & C & X).
 unfold childFlow,childGap,askingGap,askingFee. rewrite A,B,C,X. unfold toRow,trainAt.
 change (dlam (secondD k)) with (lamT 1).
 change (dkap (secondD k)) with (kapT k 1).
 rewrite <-lam3_T,<-kap3K_T. reflexivity.
Qed.
Lemma real_send k h : thirdInput k h=rowSend (secondD k) (initialUpper k) h.
Proof.
 unfold thirdInput. change (5+4*h)%nat with (localDate h).
 replace (thirdDate h) with (localDate (S h)) by (unfold thirdDate,localDate;lia).
 rewrite gap_cycle,flow_cycle. reflexivity.
Qed.
