From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e40_cross lin3e34_tr lin3e41_tow lin3e40_lvg.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition left_labels P rs r s n Bs :=
 map Z.of_N (rev Bs)=Z.of_N (6+3*s+n)::
 map (fun x=>KR P+6-3*x) (removelast (newL P r rs)).
Lemma through_row d r rs g gf s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 LvD d -> InvLd d (rs,L,Some g,Some gf) -> Firstd d r rs ->
 capS (dlam d) (dkap d) (dM d) r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E D (T & _) F C S0 R.
 pose proof D as A.
 destruct A as (HP & _ & (Hok & Hr & He) & LO & _ & _ & HD & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ D rs r L T F C J)
   as (V & _ & _ & Q & X & M & Z0 & _).
 fold P in Q,X,M,Z0,V,D0,DM,HP,B. fold x in X,M,Z0.
 assert (Band:0<=dD0 d+4*x<=4^Z.of_nat P) by (clear - LO D0 DM Z0;lia).
 rewrite <-R in V.
 pose proof (mergeU_core (dcl d) Hok Hr He P HP (dent d) (dk0 d) (dh d) (dc d)
    (KR P) (dD0 d) eq_refl HD W B (gapsOf P rs) s n G S0 V) as U.
 cbv zeta in U. rewrite R,Q,X in U.
 destruct (U Band M) as (Bs & a & b & rho & m & Y & O & I0 & A & Z1).
 exists Bs,a,b. eexists. exists rho,m.
 exact (conj Y (conj O (conj Z1 (conj I0 A)))).
Qed.
