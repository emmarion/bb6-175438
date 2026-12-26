From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e227_relay lin3e529_join lin3e529_rows lin3e532_budget lin3e540_touch lin3e540_visit lin3e561_visit lin3e571_last lin3e578_move lin3e582_cap lin3e582_flow lin3e582_step lin3i14_e476_step lin3i14_e491_instances lin3i14_e540_touch lin3i14_e578_stage lin3i14_e582_step lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_relay lin3e223_place lin3e540_visit lin3e540_touch lin3i14_e540_touch lin3e529_join.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e505_pay.exitPay lin3e257_gate.outR.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Open Scope Z_scope.
Local Opaque lin3e553_scan.upperAmount lin3e553_scan.nearEnd lin3e549_normal.regularPrice.
From L3 Require Import lin3e540_visit.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e530_ledger.inputAt.
Local Open Scope Z_scope.
Local Transparent lin3e530_ledger.inputAt lin3e257_exit.exitR.
Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K.
From L3 Require Import lin3i14_e476_step.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e554_guard.upperValue lin3e555_age.ageValue.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e532_budget lin3e529_join lin3e529_rows lin3i14_e491_instances lin3e561_visit lin3e571_last lin3e578_move lin3i14_e578_stage lin3e582_flow lin3e582_step lin3i14_e582_step lin3e582_cap.
Local Open Scope nat_scope.
Theorem route_visit n Fb i Q a p z b e w c :
 let k:=level n in 6<=k -> roomAt n Q -> e+3<=i ->
 routeAt (upperP k) (atDate k Q) a p z b e w ->
 stage n Fb i Q a p z c ->
 (a=true -> b=false -> lastPrice e w) /\
 exists dst,c -[tm]->+ dst /\ stage n Fb i (S Q) b e w dst.
Proof.
 intros k K Room Credit V. destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
 - intro F. split;[congruence|].
   exact (wide_visit _ _ _ _ _ _ _ _ _ _ _ Room Credit
     (or_intror (conj eq_refl (conj eq_refl A))) F).
 - intros (R & (f & bare & u & Idx & Money & Store) & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   rewrite (same_request k Q) in Stop |- *.
   destruct (path_stop _ _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n Fb R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   split.
   + intros _ _. exact (path_last _ _ _ _ _ _ _ Stop
       (path_price k 1 d ds row ss _ p ltac:(lia) D Stop Scale Paid)).
   + exists dst. split;[exact (progress_trans _ _ _ _ A B)|].
     exists T. split;[|exact Out].
     exists (Z.to_nat (Z.of_nat f-snd (quote a b (lin3e227_relay.balanceAt k (20+8*Q) (3+2*Q)) p))),bare,u.
     exact (conj Idx (conj (credit_back _ _ _ _ _ _ _ G Money Paid) Eq)).
 - intro F. split;[congruence|]. exact (driven_step n Fb Q ds ss C x v c p i Room Space Credit Scan F).
Qed.
