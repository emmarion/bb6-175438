From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e13_turn lin3e20_asc lin3e221_loop lin3e223_place lin3e227_relay lin3e369_relay lin3e672_lean lin3h05_origin lin3h12_origin lin3h81_walk lin3h92_shift lin3r_round lin3r_rules lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e672_lean.
Import ListNotations.
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e525_bridge.freeAt upperP.
From L3 Require Import lin3e227_relay lin3h05_origin lin3h12_origin lin3h81_walk lin3h92_shift lin3e369_relay.
Local Opaque upperP.
Local Opaque freeAtO.
Theorem walk_budgetO o n Fb R Q z c T post :
 let k:=level n in
 first_dateO o k<=Q -> budgetO o n Q -> freeAtO o n Fb R Q z c ->
 walks (upperP k) (atDateO o k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ freeAtO o n Fb T (S Q) post dst.
Proof.
 intros k L Budget H W.
 pose proof H as A0. rewrite (free_mature o n Fb R Q z c L) in A0. unfold matureO,RelayAt in A0.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A0))))) as Next. clear A0.
 replace (nextEight (indexO o Q)) with (indexO o Q+8) in Next by (unfold nextEight;lia).
 replace (twoExtra (countO o Q)) with (S (S (countO o Q))) in Next by (unfold twoExtra;lia).
 destruct (open_upO _ _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDateO in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_leftO o n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_budgetO o n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    L Budget Next C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
