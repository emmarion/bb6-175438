From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e27_inv lin3e20_zone lin3e30_carry lin3e40_cross lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e316_wide lin3e316_cross lin3e227_upper lin3e258_scale lin3e323_land lin3e323_place.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem write_wide d xs r :
 let P:=dP d in
 LvD d -> fixedClass d -> wide d -> valid_writes d xs -> Firstd d r xs ->
 fits_before d r (length xs) (AP P) -> tollL P<=outR d r (length xs) ->
 valid_writes d (fresh_prefix d r xs) /\ length (fresh_prefix d r xs)=length xs /\
 Firstd d (scaleR d r) (fresh_prefix d r xs) /\
 forall X, AscV P X r (bare P xs) (Z.to_N X) (paid_zone d r xs).
Proof.
 intros P D C W U F Fit Pay.
 destruct (wide_properties d D W) as (A & Land & Gap).
 destruct (e27_trail_next P (dh d) (dc d) (dlam d) (dkap d) (dlo d)
   (AP P) (proj1 (proj2 D)) (CrossG [dcl d] P) (fun _=>I)
   (wide_step d D Land) Gap xs r U (proj1 F) (proj2 (proj2 F)) (proj1 (proj2 F)) Fit)
   as (Y & Valid & Len & _).
 refine (conj Valid (conj Len (conj (next_first _ _ _ D C U F) _))).
 intro X. pose proof (fresh_exit d xs r D U F Gap) as O.
 destruct D as (B & _ & (Ok & Run & H) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (P0:(1<=P)%nat) by exact (Nat.le_trans 1 2 P (le_S _ _ (le_n _)) B).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) P0 Y) as V.
 cbv zeta in V. fold P in O. rewrite O,<- (KR_KU _ P0) in V. unfold tollL in Pay.
 fold P in Pos. exact (V ltac:(lia) ltac:(lia)).
Qed.
Local Open Scope nat_scope.
Definition ready_prefix d r b Rt :=
 exists xs tail, length xs=b /\ valid_writes d xs /\ Firstd d r xs /\
 Rt=trailRuns (gapsOf (dP d) xs) tail.
Lemma readable d st :
 LvD d -> wide d -> InvLd d st -> valid_writes d (rsOf st).
Proof.
 intros D W [(U & B & G & P) _].
 pose proof (proj1 (wide_properties d D W)) as L.
 refine (conj U (conj _ (conj G P))).
 eapply Forall_impl;[|exact B]. intros x H. cbv beta in H.
 exact (conj (proj1 H) (Z.le_trans _ _ _ (proj2 H) L)).
Qed.
