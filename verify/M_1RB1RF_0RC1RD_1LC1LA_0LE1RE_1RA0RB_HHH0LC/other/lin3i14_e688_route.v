From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e401_scale lin3e476_step lin3e525_bridge lin3e525_relay lin3e540_touch lin3e582_flow lin3e584_plan lin3e605_split lin3e615_cross lin3e615_edit lin3e621_exit lin3e687_row lin3e91_chain lin3e93_sweep lin3i14_e602_drive lin3i14_e612_all lin3i14_e615_cross lin3i14_e688_back lin3r_rules.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_split lin3e221_loop lin3e223_place lin3e476_step lin3e540_touch lin3e91_chain lin3e401_scale lin3e584_plan lin3e525_relay.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3b2_rle lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque bigToken lin3e224_rear.carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt.
From L3 Require Import lin3i14_e612_all lin3e615_edit lin3e582_flow lin3i14_e602_drive lin3e615_cross lin3i14_e615_cross.
Local Open Scope nat_scope.
Local Opaque exitRear lin3e529_join.newRows p4 altitude lin3e597_height.contactHeight paidRows.
From L3 Require Import lin3i14_e688_back lin3e687_row lin3e621_exit lin3e93_sweep.
Local Open Scope nat_scope.
Theorem paid_route t n bare j f Q z w c :
 let k:=level n in let p:=dbAt k t in let e:=altitude k (S t) in
 7<=k -> roomAt n Q -> 64<=j-2 -> far_scale e (farSize bare j) ->
 (Z.of_nat f<=p4 (e-3))%Z -> p+3<=reserve_at bare j ->
 measured n (Fb1R (S n)) bare j f Q true p z c ->
 routeAt (upperP k) (atDate k Q) true p z false e w ->
 exists R v last,snd (exitRear bare j e (f mod 4))=den R 0inf /\
 exitBand j e v /\ c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows v w) last.
Proof.
 intros k p e K Room Min Size Top P M V.
 destruct (forward_plan _ _ _ _ _ _ _ _ _ _ P M V)
    as (_ & s & Path & d & ds & row & ss & u & x & A & B & E & W & C & Rows).
 rewrite E in Size,Top. rewrite drop_height in Top.
 destruct (bounded_at t n bare j Q p f s d ds row ss u x K eq_refl
   (eq_sym E) Room Min Size Top A B C Rows) as (R & v & last & F & L & T & At).
 exists R,v,last. rewrite E,W. exact (conj F (conj L (conj (progress_trans _ _ _ _ Path T) At))).
Qed.
