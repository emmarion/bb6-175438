From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e15_ucls lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e306_cross lin3e288_class lin3e503_direct lin3e525_core lin3e525_pass lin3e525_tick.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition loneAdmission d r := budgeted d r [] /\ merge_test (dP d) (dD0 d) r.
Lemma lone_range d r : loneAdmission d r ->
 dlo d<=r<=dM d /\ 0<=r /\ 4*r<=4^Z.of_nat (dP d).
Proof.
 intros [[K [_ [_ B]]] _].
 change (newL (dP d) r []) with [r] in B. inversion B as [|? ? [R _] _].
 pose proof (max_width d K). pose proof (proj1 (proj2 (proj2 (proj2 K)))). lia.
Qed.
Theorem lone_cross d r s n G :
 let P:=dP d in let L:=six_gap P in let cl:=dcl d in
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 loneAdmission d r ->
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (PEof P,rho,m) /\
 merge_values P r rho m.
Proof.
 intros P L cl T E I.
 pose proof (proj1 (lone_range _ _ I)) as R.
 destruct I as [[H [HP F]] M].
 destruct H as (_ & _ & Cl & LO & _ & Gap & D & _ & B & D0 & DM & _ & _ & _ & J).
 pose proof (proj1 (tested_cross cl P _ _ r [] L HP LO Gap F J)) as C.
 assert (Band:0<=dD0 d+4*r<=4^Z.of_nat P) by (unfold P;clear - LO D0 DM R;lia).
 rewrite <- E in C.
 pose proof (pattern_merge cl Cl P HP (KR P) (dD0 d) eq_refl D B [] s n G T C) as Q.
 cbv zeta in Q. rewrite E in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & X & Y & Z0 & A & Labels).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Labels.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
   destruct Bs as [|d0 [|f tl]];try discriminate.
   injection Labels as V. apply N2Z.inj in V. subst d0. reflexivity. }
 subst Bs. exists a,b,rho,m.
 assert (J0:PEof P=(2*S P+2)%nat) by (unfold PEof;lia).
 unfold merge_values. rewrite J0. exact (conj X (conj Y (conj Z0 A))).
Qed.
