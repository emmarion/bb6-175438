From BusyCoq Require TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3e13_turn lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e525_bridge lin3e526_path lin3e672_lean.
Import ListNotations.
From L3 Require Import lin3e673_left lin3e540_touch lin3e703_shift lin3e703_ascent lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Theorem walk_lower n Fb R Q z c T post :
 let k:=level n in
 partialSpace n Q -> canLift k (20+8*(Q+2)) (3+2*(Q+2)) -> freeAt n Fb R Q z c ->
 walks (upperP k) (atDate k Q) z R post T ->
 exists dst,c -[tm]->+ dst /\ upperArrival n Fb (S Q) (denZ (upperP k) post T) dst.
Proof.
 intros k Room Test H W. pose proof (proj1 Room) as L. fold k in L.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n Fb Q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 destruct (shift_lower n Fb Q s x Bs (repeat Tp (S (N.to_nat (b-2)))) _ T post
    Room Test Next C Ge eq_refl Gap) as (last & Move & F).
 exists last. split;[|exact F]. refine (progress_trans _ _ _ _ Run _).
 unfold Walk. unfold lin3w_wipe.CHr in Move.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as U.
 rewrite app_nil_r in U. rewrite U in Move.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Move.
Qed.
