From L3 Require lin3e20_zone lin3e221_loop lin3e227_start lin3e230_fire lin3e255_tick lin3e257_gate lin3e281_clear lin3e373_cost lin3e41_inv lin3e41_tow lin3e476_step lin3e506_start lin3e513_seed lin3e525_depth lin3e525_entry lin3e525_plan lin3e526_stop lin3e526_test lin3e529_join lin3e529_rows lin3e532_budget lin3e540_entry lin3e540_start lin3e540_touch lin3e540_visit lin3e548_count lin3e550_scale lin3e558_chain lin3e559_bill lin3e559_fund lin3e560_gap lin3e560_power lin3e595_bills lin3e595_stop.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e257_gate.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e230_fire lin3e255_tick lin3e525_plan lin3e548_count lin3e550_scale lin3e20_zone lin3e540_visit lin3e540_entry lin3e540_touch lin3e540_start lin3e526_stop lin3e529_join lin3e281_clear.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay outR.
From L3 Require Import lin3e227_start.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent outR.
Local Open Scope Z_scope.
Local Opaque outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e540_start lin3e540_visit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3e476_step lin3e20_zone.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e221_loop lin3e558_chain lin3e559_bill lin3e525_depth lin3e525_entry lin3e526_test lin3e513_seed lin3e373_cost lin3e532_budget lin3e529_join lin3e529_rows lin3e230_fire lin3e506_start lin3e559_fund lin3e595_stop lin3e595_bills.
Local Open Scope nat_scope.
Lemma regular_inputs n j :
 let k:=level n in 7<=k -> lin3e506_start.reserve k j ->
 bills k 0 3 (zStart k j) (zoneT [firstD k] [requestRow k j] []) /\
 stops (firstD k) [] (requestRow k j) [] (atDate k 3).
Proof.
 intros k K B. assert (K6:6<=k) by lia. pose proof (proj1 B) as Y.
 pose proof (first_funds k j ltac:(lia) Y) as F.
 assert (C:calls k 0 3 (initialFields j) [] (firstRow k j) []).
 { exists (@nil lev). split;[reflexivity|]. exists (@nil lev). split;[reflexivity|].
   exists (@nil lev). split;[reflexivity|]. split;reflexivity. }
 destruct (priced_bills k 0 3 (initialFields j) [] (firstRow k j) [] K6 (safe_small k 3 K6 ltac:(lia))
    (conj eq_refl eq_refl) F C) as (Pay & _ & Funds).
 exact (conj Pay (priced_stop n j K B Funds)).
Qed.
From L3 Require Import lin3e41_inv lin3e255_tick lin3e281_clear lin3e257_gate.
Local Open Scope nat_scope.
Lemma same_quote k s r e :
 quote [descriptor k] [s] r e=quote [firstD k] [s] r e.
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];cbv beta iota zeta delta [quote outR descriptor firstD root d2T dP dlam dkap];reflexivity.
Qed.
Lemma same_rows k s r e :
 newRows [descriptor k] [s] r e=newRows [firstD k] [s] r e.
Proof.
 unfold newRows. rewrite same_quote. cbn [cleared zoneT]. unfold empty_row. reflexivity.
Qed.
Theorem regular_opening n j :
 let k:=level n in 7<=k -> lin3e506_start.reserve k j -> openingFour k j.
Proof.
 intros k K B. destruct (regular_inputs n j K B) as [Pay Stop].
 unfold openingFour,firstReturn. rewrite same_rows.
 exact (before_visit k 0 3 true (firstHeight k) _ _ _ _ _ Pay
    (shortVisit k 3 (firstD k) [] (requestRow k j) [] (firstHeight k)
      eq_refl Stop (scales_jump k))).
Qed.
From L3 Require Import lin3e560_gap lin3e560_power.
Local Open Scope nat_scope.
Theorem regular_priced n Fb i j c :
 let k:=level n in 7<=k -> jump_at k+3<=i -> lin3e506_start.reserve k j ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 strongPrice (jump_at k) (firstToken k j).
Proof.
 intros k K L H (R & (f & bare & u & Idx & Money & Store) & F).
 destruct (regular_inputs n j ltac:(fold k;lia) H) as (Pay & Stop).
 assert (B:firstHeight k<jump_at k) by
    exact (short_grows (lin3e230_fire.third k) (firstHeight k)).
 pose proof (proj1 (spend _ _ _ _ B L Money)) as Budget.
 assert (K6:6<=k) by lia.
 unfold firstToken,lin3e559_bill.firstValue. rewrite same_quote.
 exact (return_price 5 n Fb R 0 3 (zStart k j) (firstD k) [] (requestRow k j) [] c
   (firstHeight k) f bare u (atDate k 3) K6 ltac:(lia) ltac:(change (3<4);lia)
   (earlier_room n 3 4 ltac:(lia) (proj2 (ceiling_count n 3 K6 (safe_small k 3 K6 ltac:(lia)))))
   (same_date k) Pay eq_refl Stop
   (scales_jump k) Store Budget F).
Qed.
