From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e27_inv lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e40_cross lin3e40_lvg lin3e15_ucls lin3e41_tow lin3e20_zone.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition six_gap P := (6*lin3e0_fastphi.LpF P)%N.
Definition merge_values P r rho m :=
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true /\
 psi (FE (PEof P) tE) rho=128*4^Z.of_nat P*r+PEc (S P) (KR P) true.
Definition admissible_input d r :=
 Firstd d r [] /\ capS (dlam d) (dkap d) (dM d) r [].
Theorem loose_cross d r s n G :
 let P:=dP d in let L:=six_gap P in let cl:=dcl d in
 LvD d -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 admissible_input d r ->
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (PEof P,rho,m) /\
 merge_values P r rho m.
Proof.
 intros P L cl H T E [F Cap]. pose proof H as U.
 destruct H as (HP & _ & (Hok & Hr & He) & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ U [] r L
   (TrGL_nil _ _ _ _ _ _) F Cap J) as (C & _ & _ & _ & _ & M & R & _).
 change (dlo d<=r<=dM d) in R.
 change (r mod 4^Z.of_nat (S (dh d))=dc d) in M.
 assert (Band:0<=dD0 d+4*r<=4^Z.of_nat P) by (unfold P;clear - LO D0 DM R;lia).
 rewrite <- E in C.
 pose proof (mergeU_core cl Hok Hr He P HP (dent d) (dk0 d) (dh d) (dc d)
   (KR P) (dD0 d) eq_refl D W B [] s n G T C) as Q.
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
