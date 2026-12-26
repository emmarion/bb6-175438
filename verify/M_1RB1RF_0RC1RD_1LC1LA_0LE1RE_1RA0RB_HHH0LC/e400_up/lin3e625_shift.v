From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3e13_turn lin3e20_asc lin3e221_loop lin3e223_place lin3e224_rear lin3e280_gap lin3e525_bridge lin3e525_relay lin3e526_path lin3e529_install lin3e529_join lin3e582_path lin3e610_shift lin3e615_edit lin3e91_chain lin3e9_ret lin3r_round lin3r_rules lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e221_loop lin3e223_place lin3e224_rear lin3e526_path lin3e91_chain lin3e582_path lin3e525_relay.
Import ListNotations.
From L3 Require Import lin3e525_bridge lin3e529_install lin3e9_ret lin3b2_rle.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bigToken carryData lin3e281_clear.cleared lin3e41_tow.zoneT freeAt.
From L3 Require Import lin3e610_shift lin3e13_turn lin3r_round lin3e615_edit lin3e529_join.
Local Open Scope nat_scope.
Local Opaque lin3e540_touch.atDate level.
From L3 Require Import lin3e280_gap lin3e20_asc.
Local Open Scope nat_scope.
Theorem shift_again n Q R s x R0 Bs b c d ds row ss r p a :
 let k:=level n in let l:=freeLeft n (Fb1R (S n)) Q in
 let w:=newRows (d::ds) (row::ss) r p in
 roomAt n Q -> carryData k (20+8*Q+8) (S (S (3+2*Q))) s x ->
 shortPath d ds row ss r ->
 (2<=a)%N -> ge2 Bs -> (2<=b)%N -> c -[tm]->+ Walk l Bs b R0 ->
 gapsR Bs ([S0]^^(N.to_nat (b-2)) *> den R0 0inf)=
 [S0]^^(N.to_nat (bigToken s x-2)) *> den (rebuild (d::ds) (row::ss) r a R) 0inf ->
 exists last,c -[tm]->+ last /\
 freeAt n (Fb1R (S n)) R (S Q) (paidRows (N.to_nat (a-2)) w) last.
Proof.
 intros k l w Room Carry Short A Ge B Run Gap.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 unfold w,newRows. rewrite (change_token _ _ _ _ _ _ _ Short).
 replace (N.of_nat (N.to_nat (a-2)+2)) with a by lia.
 rewrite <-(cleared_runs _ _ _ _ _ (upperP k)) in Gap.
 destruct (shift_room_word n (Fb1R (S n)) Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ R _
    Room Carry Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
