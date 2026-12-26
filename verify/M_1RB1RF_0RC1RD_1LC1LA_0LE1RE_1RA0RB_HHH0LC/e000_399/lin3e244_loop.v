From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e8_arith lin3e11_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e227_relay lin3e228_free lin3e236_push.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e243_place lin3e223_cycle lin3e228_loop lin3e243_affine lin3e229_window lin3e243_range lin3e243_cycle lin3e244_cap lin3e244_move.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Stack3 n N k i t m l Rt r h u st c :=
 let ka:=level n in let d:=shift3 ka u r in
 series3 ka r h /\ aligned3 ka d st /\
 ThirdLoop n N k i t m l Rt d (zone3 ka st) c.
Theorem stack3_step n N k i t m l Rt r h u st c j w :
 let ka:=level n in let st':=advance3 ka (shift3 ka u r) st in
 lifts ka w -> 2*fourth fourMore k<=N -> window ka i t (S (S (S j))) ->
 2<=j -> S (S m)<=17*j ->
 S u<=h -> length (rsOf st)+u<=h -> hasSpace st ->
 Stack3 n N k i t m l Rt r h u st c ->
 exists dst, c -[tm]->+ dst /\
 Stack3 n N (fourth fourMore k) (fourth nextEight i) (fourth twoExtra t)
   (S (S m)) l Rt r h (S u) st' dst.
Proof.
 intros ka st' W J V A L D B H (F & P & Q).
 destruct (next_zone ka r h u st ltac:(unfold ka,level;lia) F D B P H)
    as (I & C).
 destruct (third_step n N k i t m l Rt _ _ _ c j w W J V A L C Q)
    as (dst & T & R).
 exists dst. exact (conj T (conj F (conj I R))).
Qed.
Definition twoZones ka r u st :=
 advance3 ka (shift3 ka (S u) r) (advance3 ka (shift3 ka u r) st).
Definition waiting (st:lst) :=
 match st with (_,_,Some _,None)=>True | _=>False end.
Definition full3 (st:lst) :=
 match st with (_,_,Some _,Some _)=>True | _=>False end.
Lemma two_shapes ka r u st : waiting st ->
 let st':=advance3 ka (shift3 ka u r) st in
 let st'':=twoZones ka r u st in
 hasSpace st /\ hasSpace st' /\ length (rsOf st')=length (rsOf st) /\
 full3 st'' /\ length (rsOf st'')=S (length (rsOf st)).
Proof.
 destruct st as [[[rs G] [g|]] [b|]];intro H;try contradiction.
 cbv zeta. unfold twoZones,advance3. cbn [hasSpace full3 rsOf fst].
 unfold newLv. rewrite !trR_length,!map_length,removelast_length,trR_length,map_length.
 cbn. auto.
Qed.
