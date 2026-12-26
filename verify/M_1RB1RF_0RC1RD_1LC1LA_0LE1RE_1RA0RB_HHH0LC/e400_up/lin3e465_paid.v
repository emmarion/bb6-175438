From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e27_inv lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_cross lin3e227_upper lin3e316_place lin3e258_scale lin3e323_land lin3e323_place lin3e323_base lin3e323_relay lin3e316_turn lin3e316_blocks lin3e443_wide lin3e336_piece.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition paid_front d r j Rt rest :=
 let P:=dP d in
 exists xs, length xs=j /\ valid_writes d xs /\ Firstd d (scaleR d r) xs /\
 (outR d r j mod mZ (dh d)=dc d)%Z /\
 Rt=trailRuns (gapsOf P xs) (placed_run P (Z.to_N (outR d r j-tollL P)) rest).
Theorem keep_payment d st r j es ts Rt :
 LvD d -> fixedClass d -> wide d -> InvLd d st -> Firstd d r (rsOf st) ->
 0<j<=length (rsOf st) -> place_guard d r j ->
 paid_front d r j (changed d r st j es ts Rt) (behind d es st ts j Rt).
Proof.
 intros D C W H F [P B] T.
 destruct (wide_prefix d st r j D W H F B (proj1 T)) as (_ & U & L & E).
 destruct (keep_front d r (rsOf st) j P (readable d st D W H) F) as [V R].
 unfold changed. rewrite <-(proj1 (two_blocks d st r j D H F B)).
 exists (written d r st j). unfold replacement. cbn [runsZ lvOf]. rewrite split_trail.
 exact (conj L (conj U (conj (next_first d r _ D C V R) (conj E eq_refl)))).
Qed.
Local Open Scope Z_scope.
Lemma exit_mod d r xs :
 LvD d -> wide d -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP (dP d)) ->
 outR d r (length xs) mod mZ (dh d)=dc d.
Proof.
 intros D W U F Fit. set (P:=dP d) in *.
 destruct (wide_properties d D W) as (A & Land & Gap).
 destruct (e27_trail_next P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit)
   as (_ & _ & _ & _ & Exit & _).
 rewrite <- (fresh_exit d xs r D U F Gap). exact Exit.
Qed.
