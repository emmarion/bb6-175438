From L3 Require lin3e257_budget lin3e257_forget lin3e41_tow lin3e525_tick lin3e551_read lin3e552_scan lin3e558_action lin3e558_chain lin3e558_quiet lin3e562_move lin3e564_forward lin3e569_track lin3e570_row.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e525_tick.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e257_budget lin3e257_forget lin3e551_read.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
From L3 Require Import lin3e552_scan.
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
From L3 Require Import lin3e257_forget lin3e558_quiet lin3e558_action.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e555_age.ageBase.
From L3 Require Import lin3e558_chain.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageBase.
From L3 Require Import lin3e257_budget lin3e562_move lin3e558_action lin3e558_quiet.
Local Open Scope nat_scope.
Local Transparent lin3e555_age.ageBase.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
From L3 Require Import lin3e564_forward lin3e558_chain.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e271_full.train_cost lin3e288_reserve.save.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT.
From L3 Require Import lin3e552_scan lin3e551_read lin3e569_track lin3e564_forward lin3e570_row.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Lemma row_quiet d r h z :
 rowFund d r h -> present d r h z -> phaseR (visible z)<>3 ->
 exists w,Rise (dP d) (rowIn d r h) z w /\ present d r (S h) w /\
   tl w=tl z /\ visible w=localNext d (rowIn d r h) (visible z).
Proof.
 intros [B M] A H.
 pose proof (proj1 (proj2 (proj1 B))) as L.
 pose proof (pay_book _ _ _ _ L A) as Y.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 A)) as (G & a & b & t & -> & J).
 assert (F:settled d (rowIn d r h) (rowList d r h) a).
 { split;[exact B|destruct a;[exact M|exact I]]. }
 destruct (quiet_rise _ _ _ _ _ _ _ H (proj2 A) F) as (w & V & S0 & T).
 pose proof (active_rise _ _ _ _ V (proj1 Y) H) as N.
 exists w. split;[exact V|]. split.
 - exact (hold_row _ _ _ _ _ L A (see_rise _ _ _ _ V) S0).
 - exact (conj T (proj1 (proj2 (read_rise d _ _ _ _ V eq_refl Y N)))).
Qed.
Definition slot3 d r h G :=
 localNext d (rowIn d r (S (S h)))
  (localNext d (rowIn d r (S h)) (localNext d (rowIn d r h) (h/2,G,None,None))).
Theorem row_three d r h G z a p :
 (forall u,h<=u<h+3 -> rowFund d r u) ->
 present d r h z -> visible z=(h/2,G,None,None) ->
 exists w,rowActions (dP d) (rowIn d r) h 3 a p z a p w /\ present d r (h+3) w /\
   tl w=tl z /\ visible w=slot3 d r h G.
Proof.
 intros F A E.
 destruct (row_quiet _ _ _ _ (F h ltac:(lia)) A ltac:(rewrite E;discriminate)) as (w & W & B & T & J).
 rewrite E in J.
 destruct (row_quiet _ _ _ _ (F (S h) ltac:(lia)) B ltac:(rewrite J;discriminate)) as (v & V & C & U & K).
 rewrite J in K.
 destruct (row_quiet _ _ _ _ (F (S (S h)) ltac:(lia)) C ltac:(rewrite K;discriminate))
   as (y & Y & D & X & L).
 rewrite K in L. rewrite U,T in X. replace (h+3) with (S (S (S h))) by lia.
 exists y. split;[|exact (conj D (conj X L))].
 exists a,p,w. split;[apply onward;exact W|].
 exists a,p,v. split;[apply onward;exact V|].
 exists a,p,y. split;[apply onward;exact Y|]. repeat split;reflexivity.
Qed.
