From BusyCoq Require Helper.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker lin3e20_zone lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e223_place lin3e227_upper lin3e236_fresh lin3e236_deposit.
Import ListNotations.
From L3 Require Import lin3e241_size lin3e221_loop lin3e243_place lin3e228_loop lin3e227_above lin3e25_body lin3e197_span.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition far3 n g tail:=mk6 *> lin3e197_span.behind (odd4 n) g tail.
Lemma expose3 n y g tail : Fin tail ->
 exists Rt, far3 n g tail=den Rt 0inf /\
 savedRear y (lin3e197_span.behind (odd4 n) g tail) =
 denZ (front3 (level n)) (zone3 (level n) (freshL [] y)) Rt.
Proof.
 intro R. assert (H:Fin (far3 n g tail)).
 { unfold far3,lin3e197_span.behind.
   apply Fin_app. apply Fin_pow. apply Fin_trainR. apply Fin_app.
   apply Fin_pow. apply Fin_app. apply Fin_pow. exact R. }
 destruct H as (Rt & E). exists Rt. split;[exact E|].
 change (savedRear y (lin3e197_span.behind (odd4 n) g tail) =
   denZ (front3 (level n)) [([N.of_nat (y-2)],None,None)] Rt).
 rewrite denZ_cons,trailR_one,Nat2N.id.
 unfold savedRear,far3 in *. rewrite E. reflexivity.
Qed.
Lemma fresh_suffix n N k i t l rs y c R R' :
 den R 0inf = den R' 0inf ->
 Loop n N k i t l R (freshL rs y) c -> Loop n N k i t l R' (freshL rs y) c.
Proof.
 intros E (A & H). split;[exact A|].
 set (ka:=level n) in *.
 assert (Z0:denZ (upperP ka) (zone ka (freshL rs y)) R =
    denZ (upperP ka) (zone ka (freshL rs y)) R').
 { unfold zone,freshL. cbn [zoneOf lvOf]. rewrite !denZ_cons.
   cbn [runsA runsB runsZ]. rewrite E. reflexivity. }
 rewrite <- Z0. exact H.
Qed.
