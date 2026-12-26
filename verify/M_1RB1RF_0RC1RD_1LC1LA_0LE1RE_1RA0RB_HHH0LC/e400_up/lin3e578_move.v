From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e221_loop lin3e223_cycle lin3e223_place lin3e224_margin lin3e227_relay lin3e228_loop lin3e369_depth lin3e369_relay lin3e502_date lin3e510_open lin3e525_bridge lin3e525_relay lin3e525_young lin3e577_tick lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e223_place.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e502_date lin3e227_relay.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
From L3 Require Import lin3e369_depth lin3e369_relay lin3e228_loop lin3e224_margin lin3e223_cycle lin3e221_loop lin3e137_cnt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3e510_open.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque upperP balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque upperP balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Opaque balanceAt.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K upperP lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K balanceAt lin3e504_age.aged lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e504_hist.due.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e504_age.aged lin3e504_hist.due upperP.
Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Open Scope nat_scope.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent upperP.
From L3 Require Import lin3e525_young.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque balanceAt.
From L3 Require Import lin3e525_bridge lin3e224_margin lin3e228_loop.
Local Open Scope nat_scope.
Definition roomAt n Q :=
 2*(18+4*S Q)<=cntA (S n) false /\
 margin (level n) (20+8*Q+8*2) (3+2*Q+2*2).
From L3 Require Import lin3e525_relay lin3e577_tick.
Local Open Scope nat_scope.
Theorem early_up n Fb R Q z z' c :
 let ka:=level n in Q<first_date ka ->
 freeAt n Fb R Q z c -> goesUp (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka D H T. unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 pose proof (Nat.Div0.mul_div_le (ka-12) 8) as V. change (8*first_date ka<=ka-12) in V.
 assert (K:20<=ka) by lia.
 assert (N:20+8*Q+8+16<=cntA (S n) false).
 { pose proof (kL_ge (S n)). unfold cntA. unfold ka,level in *. destruct (Nat.even (S n));lia. }
 destruct (young_move n Fb c (20+8*Q) (3+2*Q) z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) N (all_lower ka K Q D) H
    (fun X=>ltac:(pose proof (T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 replace (20+8*S Q) with (20+8*Q+8) by lia.
 replace (3+2*S Q) with (S (S (3+2*Q))) by lia.
 destruct (S Q <? first_date ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 apply mature_at;[exact K|exact J|fold ka;lia| |].
 all: replace (20+8*S Q) with (20+8*Q+8) by lia;
      replace (3+2*S Q) with (S (S (3+2*Q))) by lia;assumption.
Qed.
Theorem free_up n Fb R Q z z' c :
 let ka:=level n in roomAt n Q ->
 freeAt n Fb R Q z c ->
 goesUp (upperP ka) (balanceAt ka (20+8*Q) (3+2*Q)) z z' ->
 exists dst, c -[tm]->+ dst /\ freeAt n Fb R (S Q) z' dst.
Proof.
 intros ka [J M] H T.
 destruct (lt_dec Q (first_date ka)) as [D|D];[exact (early_up _ _ _ _ _ _ _ D H T)|].
 assert (D0:first_date ka<=Q) by lia.
 unfold freeAt in *. fold ka in H |- *.
 rewrite (proj2 (Nat.ltb_ge _ _) D0) in H.
 rewrite (proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
 unfold mature in *.
 assert (W:window ka (20+8*Q) (3+2*Q) 2)
   by exact (conj (current_range ka Q D0) (conj (le_n _) M)).
 pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W 2 (le_n _)) as [A _].
 pose proof (window_both _ _ _ _ _ _ (proj1 H) (proj1 (proj2 (proj2 H))) W) as F.
 assert (U:upperStep ka (20+8*Q) (3+2*Q) z z').
 { intros x y _. pose proof (T (Z.of_N (bigToken x y))) as L.
   rewrite N2Z.id in L. exact L. }
 replace (18+4*S Q) with (fourMore (18+4*Q)) in J |- * by (unfold fourMore;lia).
 replace (20+8*S Q) with (nextEight (20+8*Q)) by (unfold nextEight;lia).
 replace (3+2*S Q) with (twoExtra (3+2*Q)) by (unfold twoExtra;lia).
 replace (20+8*Q+8*2) with (nextEight (nextEight (20+8*Q))) in A by (unfold nextEight;lia).
 replace (3+2*Q+2*2) with (twoExtra (twoExtra (3+2*Q))) in A by (unfold twoExtra;lia).
 destruct (relay_both n false _ _ _ _ _ _ _ R c J F (le_n _) A U H)
     as (mid & dst & w & _ & B & C & X).
 exists dst. exact (conj (progress_trans _ _ _ _ B C) X).
Qed.
