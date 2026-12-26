From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e9_unit lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge lin3e27_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e236_deposit lin3e236_place lin3e238_guard lin3e40_cross lin3e40_lvg lin3e40_l3 lin3e38_lvl lin3e15_inst lin3e15_ucls.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition topSix ka := (6*lin3e0_fastphi.LpF (front3 ka))%N.
Definition even4 ka:=(2*S (front3 ka)+2)%nat.
Definition charge4 ka r :=
 let P:=front3 ka in 128*4^Z.of_nat P*r+PEc (S P) (KR P) true.
Definition merged4 ka r rho m :=
 let P:=front3 ka in
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*r+OGc (S P) (KR P) true /\
 psi (FE (even4 ka) tE) rho=charge4 ka r.
Lemma six3 ka : (ret3 ka-2)%N=topSix ka.
Proof.
 unfold ret3,topSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia.
Qed.
Theorem cross3 ka r s n G :
 let P:=front3 ka in let L:=topSix ka in let cl:=ucz3 lin3k_phi.pA in
 (3<=ka)%nat -> (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 allows3 ka r ->
 exists a b rho m,
 Crosses P s n G [L] [bigToken s n] a b (L-ue cl) /\
 mergeB (S P) a b (L-ue cl) (dtsN P)=Some (even4 ka,rho,m) /\
 merged4 ka r rho m.
Proof.
 intros P L cl K T E (F & Cap).
 pose proof (lvg3_K _ K) as H. change (PL ka 2) with P in H.
 pose proof H as U.
 destruct H as (HP & _ & (Hok & Hr & He) & LO & _ & _ & D & W & B & D0 & DM & _ & _ & _ & J).
 destruct (crossG_core _ _ _ _ _ _ _ _ _ _ _ U [] r L
   (TrGL_nil _ _ _ _ _ _) F Cap J) as (C & _ & _ & _ & _ & M & R & _).
 change (lo3K ka<=r<=M3K ka) in R.
 change (r mod 4^Z.of_nat (S (ka+7))=c3h ka) in M.
 assert (Band:0<=D03K ka+4*r<=4^Z.of_nat P) by (clear - LO D0 DM R;lia).
 rewrite <- E in C.
 pose proof (mergeU_core cl Hok Hr He P HP false (ka+7) (ka+7) (c3h ka)
   (KR P) (D03K ka) eq_refl D W B [] s n G T C) as Q.
 cbv zeta in Q. rewrite E in Q.
 destruct (Q Band M) as (Bs & a & b & rho & m & X & Y & Z0 & A & Labels).
 change (map Z.of_N (rev Bs)=[Z.of_N (bigToken s n)]) in Labels.
 assert (Eq:Bs=[bigToken s n]).
 { apply (f_equal (@rev Z)) in Labels. rewrite <-map_rev,rev_involutive in Labels.
   destruct Bs as [|d [|f tl]];try discriminate.
   injection Labels as V. apply N2Z.inj in V. subst d. reflexivity. }
 subst Bs. exists a,b,rho,m. exact (conj X (conj Y (conj Z0 A))).
Qed.
