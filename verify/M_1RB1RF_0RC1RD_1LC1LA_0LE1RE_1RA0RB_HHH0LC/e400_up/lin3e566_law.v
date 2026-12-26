From L3 Require lin3e257_exit lin3e27_geo lin3e302_test lin3e304_many lin3e39_inst lin3e40_w4 lin3e41_fin lin3e41_tow lin3e437_six lin3e514_deficit lin3e530_ledger lin3e549_gate lin3e549_second lin3e549_weight lin3e550_first lin3e550_gain lin3e554_origin lin3e554_source lin3e565_seed lin3e565_tail lin3e566_core lin3e566_ready lin3e566_weight.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e257_exit lin3e530_ledger lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e549_weight lin3e302_test lin3e549_gate lin3e304_many lin3e549_second lin3e550_gain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e550_first lin3e41_fin lin3e514_deficit.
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
From L3 Require Import lin3e554_source lin3e554_origin.
Local Open Scope Z_scope.
Local Transparent inputAt exitR.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e514_deficit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e514_deficit.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
From L3 Require Import lin3e565_seed lin3e549_weight lin3e566_weight.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
From L3 Require Import lin3e566_core lin3e565_tail lin3e566_ready lin3e549_second lin3e549_gate lin3e554_origin lin3e304_many lin3e40_w4.
Local Open Scope Z_scope.
Definition thirdBase k := childWeight (upstairs k) lam3 (basePrice k).
Definition thirdPrice k h := lamT 2^Z.of_nat h*thirdBase k.
Definition thirdValue k h := (thirdPrice k h-kapT k 2)/(lamT 2-1).
Lemma third_growth : 2<=lamT 2.
Proof. exact (lamNext_ge _ (proj1 high_scale)). Qed.
Lemma next_scale3 k : lamNext (dlam (secondD k))=lamT 2.
Proof. reflexivity. Qed.
Lemma next_offset3 k : kapLv (dlam (secondD k)) (dkap (secondD k)) (dP (secondD k))=kapT k 2.
Proof. cbn [secondD d3K dlam dkap dP]. exact (eq_sym (kapT_S k 1)). Qed.
Lemma scale3_here k : dlam (secondD k)=lam3.
Proof. exact (eq_sym lam3_T). Qed.
Lemma offset3_here k : dkap (secondD k)=kap3K k.
Proof. exact (eq_sym (kap3K_T k)). Qed.
Theorem third_mass k x h :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 vL (lamT 2) (kapT k 2) (thirdInput k h)=thirdPrice k h.
Proof.
 intros K X H. rewrite real_send.
 pose proof (stream_mass (secondD k) (initialUpper k) h
    (fun i B=>stream_ready k x i K X ltac:(lia))) as M.
 unfold upMass in M.
 rewrite (next_offset3 k),(next_scale3 k),(scale3_here k),(offset3_here k) in M.
 assert (E:vL lam3 (kap3K k) (initialUpper k)=basePrice k)
    by (rewrite first_upper,first_weight by exact K;reflexivity).
 rewrite E in M. exact M.
Qed.
Theorem third_formula k x h :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdInput k h=thirdValue k h.
Proof.
 intros K X H. unfold thirdValue. rewrite <-(third_mass k x h K X H).
 pose proof third_growth. unfold vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia.
 reflexivity.
Qed.
Theorem third_progression k x h :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdInput k h=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) h.
Proof.
 intros K X H.
 rewrite <-(third_formula k x 0 K X ltac:(lia)),!real_send.
 rewrite (stream_law (secondD k) (initialUpper k) h
   (fun i B=>stream_ready k x i K X ltac:(lia))).
 rewrite (start_payment _ _ (stream_ready k x 0 K X ltac:(lia))). unfold childTerm. rewrite (next_offset3 k),(next_scale3 k). reflexivity.
Qed.
Theorem third_test k x h m :
 (60<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 (exitR (lamT 2) (kapT k 2) (thirdInput k h) m<=M4K k <->
    priceTest (lamT 2) (threshold k 2) (thirdPrice k h) m).
Proof.
 intros K X H. unfold priceTest. rewrite exact_fit by exact third_growth.
 rewrite (third_mass k x h K X H). reflexivity.
Qed.
