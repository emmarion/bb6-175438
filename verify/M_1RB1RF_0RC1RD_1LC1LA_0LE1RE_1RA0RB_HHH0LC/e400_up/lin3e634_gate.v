From L3 Require lin3e288_reserve lin3e306_gap lin3e34_tr lin3e41_tow lin3e42_fast lin3e520_gaps lin3e537_cross lin3e570_lift lin3e570_slots lin3e572_short lin3e572_start lin3e583_lift lin3e615_edit lin3e630_seed lin3e633_marker lin3e634_pass.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e615_edit lin3e41_tow lin3e42_fast lin3e520_gaps.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e279_rows.child_size lin3e540_touch.atDate lin3e525_bridge.freeAt lin3e529_join.newRows.
From L3 Require Import lin3e633_marker lin3e634_pass lin3e570_lift lin3e570_slots lin3e630_seed lin3e572_start lin3e306_gap lin3e537_cross.
Local Open Scope nat_scope.
Local Opaque lin3e578_head.rootCall paidRows.
From L3 Require Import lin3e288_reserve lin3e572_short lin3e583_lift lin3e520_gaps.
Local Open Scope nat_scope.
Lemma next_four d r h :
 RegA (dP d) -> fourFund d r h -> fourFund d r (h+4) ->
 routeGate d r (h+4) (keptAt d r h).
Proof.
 intros R [F T] [A B]. split;[exact A|]. split;[exact B|].
 apply rich_gap.
 - exact R.
 - apply rich_return;[exact R| |exact (proj1 (proj2 T))].
   exact (proj1 (price_cap d r (h+3) (F (h+3) ltac:(lia)))).
 - exact (proj1 (price_cap d r (h+4) (A (h+4) ltac:(lia)))).
 - exact (proj2 (price_cap d r (S (h+4)) (A (S (h+4)) ltac:(lia)))).
Qed.
Lemma replace_last d r h G z t v :
 emptySlots d r h G z t -> t<>[] ->
 emptySlots d r h G (paidRows v z) (paidRows v t).
Proof.
 intros (((A & E) & B) & V & T) L.
 destruct A as (rs & G0 & a & b & s & -> & M).
 change (s=t) in T. subst s. rewrite paid_cons by exact L.
 split;[|exact (conj V eq_refl)].
 split;[|exact B]. split;[|exact E].
 exists rs,G0,a,b,(paidRows v t). exact (conj eq_refl M).
Qed.
Lemma leaf_marker f C y u :
 dP f=C -> RegA C -> loneAdmission f y -> short_gap C u ->
 marked C y (singleton C u) C y u (lin3e520_gaps.fresh 2).
Proof. intros <- R M H. unfold marked. exists (@nil ldat),(@nil lst). exact (conj (at_marker f y u R M H) (conj eq_refl eq_refl)). Qed.
