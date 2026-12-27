(* 3 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e184_to_e227_upper e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start
 e246_to_i25_sizes e313_entry_to_entry e313_to_e593_input e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e491_to_e706_join e499_to_e512_hit
 e522_to_e566_weight.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e437_six.
Import lin3e221_loop lin3e41_fin lin3e257_measured lin3e374_dates lin3e313_peel.
Local Open Scope nat_scope.
Definition secondD ka := d3K ka (ka+7) (ka+8) 3.
Local Opaque next_cash remB.
End lin3e437_six.

Module lin3e562_fields.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma slot_offsets u :
 u mod 4=1 ->
 S (u/2)=S u/2 /\ S (u/2)=S (S u)/2 /\ S (S (u/2))=S (S (S u))/2.
Proof.
 intro E. pose proof (Nat.div_mod u 4 ltac:(lia)).
 pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
 pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S u)) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (S u)) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S (S (S u))) 2 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S (S (S u))) 2 ltac:(lia)). lia.
Qed.
End lin3e562_fields.

Module lin3e566_core.
Import lin3e530_ledger lin3e41_tow lin3e39_inst lin3e550_gain lin3e41_fin lin3e437_six lin3e554_source lin3e562_history lin3e562_fields
 lin3e563_numeric lin3e565_pass lin3e565_seed lin3e549_fee lin3e549_field lin3e566_stream lin3e39_link lin3e549_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lam3 kap3K lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Local Transparent lin3e257_exit.exitR.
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
End lin3e566_core.
