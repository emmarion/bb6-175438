From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e103_asc lin3e13_turn lin3e20_asc lin3e20_zone lin3e221_loop lin3e223_place lin3e360_open lin3e368_origin lin3e55_chk lin3e661_stack lin3e672_lean lin3e673_carry lin3e673_left lin3e76_res lin3e96_ind lin3h05_origin lin3h07_all lin3h07_shift lin3h12_origin lin3r_round lin3r_rules lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e103_asc lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e661_stack lin3e672_lean.
Import ListNotations.
From L3 Require Import lin3e673_left lin3e673_carry.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3e673_left lin3e673_carry lin3e96_ind lin3e76_res lin3e368_origin lin3e360_open lin3h05_origin lin3h07_shift lin3h07_all lin3h12_origin.
Local Opaque upperP.
Lemma finite_leftO o n Fb Q : FinS (freeLeftO o n Fb Q).
Proof.
 assert (L:FinS (Lres (S n) Fb)).
 { unfold Lres. destruct (Nat.even (S n)).
   - unfold LOd,LO. apply finite_stack,finite_stack. exists (@nil run). reflexivity.
   - unfold LE,lin3e55_chk.LAZ. apply finite_stack,finite_stack,finite_stack.
     exists (@nil run). reflexivity. }
 unfold freeLeftO,from_index,restAt. destruct (Q <? _);apply FinS_ls;apply finite_reserve;exact L.
Qed.
Local Opaque freeAtO.
Theorem free_walkO o n Fb R Q z c T post :
 let k:=level n in
 (Q<first_dateO o k -> origin o<=Q) -> roomAtO o n Q -> freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k Young Room H W.
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_leftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_roomO o n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    Young Room C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
Theorem walk_paidO o n Fb Q depth z R c C x w paid pre post B T :
 let k:=level n in let P:=upperP k in let r:=atDateO o k Q in
 (Q<first_dateO o k -> origin o<=Q) -> roomAtO o n Q -> freeAtO o n Fb R Q z c ->
 repaid depth P r z C x w paid ->
 runsZ C w R=runsZ C pre B -> walks C x pre B post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) (paid++post) dst.
Proof.
 intros k P r Young Room H Pay E W.
 assert (U:walks C x w R post T).
 { intros X G s m A F V l L. unfold Arr,denZ at 1. rewrite E. exact (W X G s m A F V l L). }
 exact (free_walkO _ _ _ _ _ _ _ _ _ Young Room H (stack_walk _ _ _ _ _ _ _ _ _ _ _ Pay U)).
Qed.
