From L3 Require lin3e236_deposit lin3e252_amount lin3e252_cycle lin3e252_link lin3e257_exit lin3e259_origin lin3e41_tow lin3e437_six lin3e549_fee lin3e549_field lin3e549_weight lin3e550_first lin3e554_guard lin3e555_age lin3e565_tail lin3e566_core lin3e566_law lin3e566_ready lin3e566_stream.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e41_tow lin3e259_origin.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e549_fee lin3e549_weight lin3e549_field.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e437_six.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
From L3 Require Import lin3e554_guard.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt exitR.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque ageBase.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
From L3 Require Import lin3e554_guard.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque upperValue ageBase.
Local Open Scope nat_scope.
Local Transparent ageBase.
From L3 Require Import lin3e555_age.
Local Open Scope Z_scope.
Local Opaque upperValue ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e549_fee lin3e549_weight lin3e549_field lin3e566_stream.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core lin3e565_tail lin3e566_law lin3e252_link lin3e252_cycle lin3e252_amount lin3e236_deposit lin3e259_origin lin3e555_age lin3e566_ready.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
Lemma calculated d r h : rowReady d r h ->
 rowSend d r h=
 (income d (rowCore d r h)+60+linkPhi d (nextCore d (rowCore d r h)))/15.
Proof.
 intros (D & R & A & B & H).
 unfold rowSend. rewrite step_core by exact (proj1 (proj2 D)).
 pose proof (restored _ _ H) as T. fold (rowGap d r h) in T.
 pose proof (fromRow_exact _ _ D A) as J.
 pose proof (toRow_exact _ _ _ D R B H) as Y.
 symmetry. apply exact_quotient;[lia|]. lia.
Qed.
Lemma base_core k h :
 coreAt k h=ageValue k (3+2*h) (1+2*h).
Proof.
 unfold coreAt,rowCore,cycleCore. rewrite scale3_here,offset3_here.
 change (upperValue k (4+4*h) (1+2*h)=ageValue k (3+2*h) (1+2*h)).
 rewrite age_at by lia. replace (4+4*h-(1+2*h))%nat with (3+2*h)%nat by lia. reflexivity.
Qed.
Local Transparent budget4.
Theorem third_budget k x h :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdValue k h=budget4 k (ageValue k (3+2*h) (1+2*h)).
Proof.
 intros K X H. rewrite <-(third_formula k x h K X H),real_send.
 rewrite (calculated _ _ _ (stream_ready k x h K X H)). fold (coreAt k h).
 rewrite base_core. unfold income,linkPhi,nextCore,budget4,give4,cost4,next4. cbv zeta.
 rewrite scale3_here,offset3_here. change (dP (secondD k)) with (front3 k). reflexivity.
Qed.
