From BusyCoq Require Individual62 TM.
From L3 Require lin3e221_loop lin3e229_hit lin3e41_tow lin3e521_scale lin3e550_first lin3e552_scan lin3e583_pass lin3e614_seed lin3e617_lift lin3e617_path lin3e619_guard lin3e619_place lin3e619_short lin3e619_top lin3e93_sweep lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e229_hit lin3e41_tow lin3e521_scale lin3e552_scan lin3e583_pass lin3e93_sweep lin3e614_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e19_cert.debc lin3e27_law.U16' lin3e227_upper.tollL.
From L3 Require Import lin3e619_place.
Local Open Scope nat_scope.
Local Opaque lin3e619_balance.savedWord lin3e271_full.train_cost lin3e619_balance.mergeFee.
From L3 Require Import lin3e619_guard.
Local Open Scope nat_scope.
Local Opaque hitY hitValue lin3e230_cost.thirdGap.
From L3 Require Import lin3e617_path lin3e617_lift lin3e221_loop lin3e550_first.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e619_top lin3e619_short.
Local Open Scope nat_scope.
Lemma earlier_clock ds i j : i<=j -> clockAt ds i<=clockAt ds j.
Proof.
 intro A. replace j with (i+(j-i)) by lia. rewrite clock_ticks. lia.
Qed.
Lemma paid_prefix ds i j : i<=j -> due ds j -> due ds i.
Proof.
 intro A. induction ds as [|[d r] ds IH];[trivial|].
 intros [B V]. split;[|exact (IH V)]. intros x H.
 exact (B x (Nat.le_trans _ _ _ H (earlier_clock ds _ _ A))).
Qed.
From L3 Require Import lin3e583_pass.
Theorem detailed_request n Fb R ds d g u c x p z :
 let k:=level n in let P:=dP d in
 7<=k -> firstPrice k x -> clockAt ds 3<=x ->
 lin3e617_lift.pending n Fb R ds P g 1 (merged P (g 0) u) c ->
 due ds 3 -> armed d u (g 0) (g 1) (g 2) z -> shortInterval P (g 0) u ->
 (4*hitY P (g 0%nat) (g 1%nat) z<=p4 (2*S P+2))%Z -> spacing P p ->
 exists v dst,c -[tm]->+ dst /\
  waitingAt n Fb R ds P g 2 (dbHeight P p) (dvHeight P p) v dst /\
  observed P (g 2) (readyPair P (g 0) (g 1) u) v /\ v<>[] /\ List.tl v=[].
Proof.
 intros k P K X H T B A J U S0.
 pose proof A as (_ & Seed & L & F & _).
 assert (M:routeActions P g 1 1 false 0 (merged P (g 0) u) false 0 (readyPair P (g 0) (g 1) u)).
 { exists false,0,(readyPair P (g 0) (g 1) u).
   split;[exact (place_visit _ _ _ _ _ _ Seed L F)|]. repeat split. }
 destruct (advance_calls n Fb R ds P g 1 _ c x 1 _ K X
   (Nat.le_trans _ _ _ (earlier_clock ds 2 3 (le_S _ _ (le_n 2))) H)
   (le_n 1) T (paid_prefix ds 2 3 ltac:(lia) B) M) as (b & Run & N).
 destruct (short_pair _ _ _ _ _ _ p A J U S0) as (v & V & At).
 destruct (expose_request n Fb R ds P g 2 _ b x _ _ v K X H N B V) as (dst & Path & W).
 exists v,dst. exact (conj (progress_evstep_trans _ _ _ _ Run Path) (conj W At)).
Qed.
