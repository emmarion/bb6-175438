From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3e9_unit lin3e9_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e41_tow lin3e230_enter lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e306_cross lin3e299_loose lin3e42_fast lin3e306_gap lin3e306_contact.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition encounter P u :=
 forall d r s n G Rt l, dP d=P -> LvD d -> admissible_input d r ->
 (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 contact_info P r u /\
 upAt P l s n G (den (runsZ P [loose P u] Rt) 0inf) -[tm]->+
 contact_at P r u (ls l (btoks [bigToken s n])) (den Rt 0inf).
Lemma on_arrival P u :
 RegA P -> short_gap P u -> encounter P u.
Proof.
 intros R H d r s n G Rt l E K B L T. subst P.
 exact (loose_contact d r s n G u Rt l R K B H L T).
Qed.
