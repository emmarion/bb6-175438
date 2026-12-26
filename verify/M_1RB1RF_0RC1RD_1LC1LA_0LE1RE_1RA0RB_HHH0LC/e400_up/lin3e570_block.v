From L3 Require lin3e39_link lin3e41_tow lin3e549_fee lin3e552_max lin3e561_cash lin3e566_core lin3e566_stream lin3e570_row lin3e570_slots lin3e570_tune.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e39_link.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e549_fee.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e552_max.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e552_max.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e561_cash.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e561_cash.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e549_fee lin3e566_stream lin3e39_link.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e552_max lin3e566_core lin3e566_stream lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
From L3 Require Import lin3e570_slots lin3e570_tune lin3e561_cash.
Local Open Scope nat_scope.
Definition blockPaid d r h :=
 (forall u,localDate h<=u<localDate h+4 -> rowFund d r u) /\
 permits d (rowPrice d r (localDate h+3)) (feeAt d r (localDate h)).
Lemma block_lv d r h : blockPaid d r h -> LvD d.
Proof.
 intros [F _]. exact (proj1 (proj1 (F (localDate h) ltac:(lia)))).
Qed.
Lemma price_bounds d r h : rowFund d r h -> (0<=rowPrice d r h<=dM d)%Z.
Proof.
 intros [B M]. rewrite <-(proj1 (price_position d r h (proj1 (proj2 (proj1 B))))).
 exact (conj (credited _ _ _ B) (last_bounded _ _ _ B)).
Qed.
Lemma row_diagonal d r h :
 (2<=dlam d)%Z ->
 let x:=rowCore d r h in let u:=localDate h in let l:=dlam d in let c:=dkap d in
 rowPrice d r u=reG l c x /\ rowPrice d r (S u)=rbG l c x /\
 rowPrice d r (S (S u))=rcG l c x /\ rowPrice d r (u+3)=rdG l c x.
Proof. exact (diagonal (dlam d) (dkap d) r h). Qed.
Lemma kept_gap d r h : (2<=dlam d)%Z -> keptAt d r (localDate h)=rowGap d r h.
Proof.
 intro L. destruct (row_diagonal d r h L) as (_ & B & C & E).
 unfold keptAt,feeAt. rewrite B,C,E. reflexivity.
Qed.
Lemma sent_gap d r h G :
 (2<=dlam d)%Z -> sentAt d r (localDate h) G=toRow d (rowCore d r h) G.
Proof.
 intro L. destruct (row_diagonal d r h L) as (A & B & C & E).
 unfold sentAt,feeAt,savedAt. rewrite A,B,C,E. reflexivity.
Qed.
