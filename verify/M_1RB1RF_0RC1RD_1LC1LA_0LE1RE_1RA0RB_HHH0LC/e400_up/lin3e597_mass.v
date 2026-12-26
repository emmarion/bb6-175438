From L3 Require lin3e236_deposit lin3e252_amount lin3e252_cycle lin3e252_link lin3e257_exit lin3e259_origin lin3e27_geo lin3e302_test lin3e304_many lin3e39_inst lin3e40_w4 lin3e41_tow lin3e437_six lin3e530_ledger lin3e549_gate lin3e549_normal lin3e549_second lin3e549_weight lin3e550_first lin3e554_source lin3e555_age lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_weight lin3e567_identify lin3e595_mass lin3e597_stream.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e257_exit lin3e530_ledger lin3e236_deposit lin3e41_tow lin3e39_inst lin3e259_origin lin3e549_weight lin3e302_test lin3e549_gate lin3e304_many lin3e549_second lin3e549_normal lin3e550_first lin3e437_six lin3e554_source lin3e555_age lin3e565_seed lin3e566_weight lin3e566_core lin3e565_tail lin3e40_w4 lin3e566_law lin3e595_mass lin3e252_amount lin3e252_cycle lin3e252_link lin3e597_stream lin3e567_identify.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e554_guard.upperValue ageValue lin3e230_cost.thirdGap lin3e257_div.bill lin3e227_upper.tollL lin3e562_history.lastAt lin3e271_full.train_cost lin3e288_reserve.save.
Theorem mass_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 vL (lamT 2) (kapT k 2) (thirdInput k h)=thirdPrice k h.
Proof.
 intros K X H. rewrite real_send.
 pose proof (stream_mass (secondD k) (initialUpper k) h
    (fun i B=>ready_regular k x i K X ltac:(lia))) as M.
 unfold upMass in M.
 rewrite (next_offset3 k),(next_scale3 k),(scale3_here k),(offset3_here k) in M.
 assert (E:vL lam3 (kap3K k) (initialUpper k)=basePrice k)
    by (rewrite initial_mass by exact K;unfold regularPrice;rewrite Z.pow_0_r,Z.mul_1_l;reflexivity).
 rewrite E in M. exact M.
Qed.
Theorem formula_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdInput k h=thirdValue k h.
Proof.
 intros K X H. unfold thirdValue. rewrite <-(mass_regular k x h K X H).
 pose proof third_growth. unfold vL. rewrite Z.add_simpl_r,Z.mul_comm,Z.div_mul by lia.
 reflexivity.
Qed.
Theorem progression_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdInput k h=inputAt (lamT 2) (kapT k 2) (thirdValue k 0) h.
Proof.
 intros K X H.
 rewrite <-(formula_regular k x 0 K X ltac:(lia)),!real_send.
 rewrite (stream_law (secondD k) (initialUpper k) h
   (fun i B=>ready_regular k x i K X ltac:(lia))).
 rewrite (start_payment _ _ (ready_regular k x 0 K X ltac:(lia))). unfold childTerm. rewrite (next_offset3 k),(next_scale3 k). reflexivity.
Qed.
Theorem test_regular k x h m :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 (exitR (lamT 2) (kapT k 2) (thirdInput k h) m<=M4K k <->
    priceTest (lamT 2) (threshold k 2) (thirdPrice k h) m).
Proof.
 intros K X H. unfold priceTest. rewrite exact_fit by exact third_growth.
 rewrite (mass_regular k x h K X H). reflexivity.
Qed.
Local Transparent budget4.
Theorem budget_regular k x h :
 (6<=k)%nat -> firstPrice k x -> (h<thirdLength x)%nat ->
 thirdValue k h=budget4 k (ageValue k (3+2*h) (1+2*h)).
Proof.
 intros K X H. rewrite <-(formula_regular k x h K X H),real_send.
 rewrite (calculated _ _ _ (ready_regular k x h K X H)). fold (coreAt k h).
 rewrite base_core. unfold income,linkPhi,nextCore,budget4,give4,cost4,next4. cbv zeta.
 rewrite scale3_here,offset3_here. change (dP (secondD k)) with (front3 k). reflexivity.
Qed.
