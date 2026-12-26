From L3 Require lin3b1_jump lin3e0_fastphi lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e257_gate lin3e276_trail lin3e27_merge lin3e34_tr lin3e41_tow lin3e503_direct lin3e525_core lin3e525_pass lin3e525_tick lin3e9_unit lin3r13_psi lin3t_round.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3b1_jump lin3r13_psi lin3e9_unit lin3e11_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e34_tr lin3e503_direct lin3e41_tow lin3e257_gate.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt lin3e257_div.bill.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e38_k2.kap2K lin3e38_k2.c2K lin3e223_place.upperP lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e223_place.upperP.
Local Open Scope Z_scope.
Local Opaque KR OGc PEc lin3e16_child.FF psi lin3e27_law.CD.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Transparent lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Opaque lin3e223_place.upperP.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Transparent lin3e223_place.upperP.
From L3 Require Import lin3e525_tick.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Transparent lin3e227_relay.balanceAt.
From L3 Require Import lin3e525_pass.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3e525_core lin3e525_pass lin3e276_trail.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Opaque lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill outR lin3e229_hit.hitValue KR.
Definition scanned d r rs := budgeted d r rs /\
 merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) /\
 lastPaid (dP d) r rs=outR d r (length rs).
Lemma scan_labels d r rs s n G :
 let P:=dP d in let L:=(6*lin3e0_fastphi.LpF P)%N in
 let x:=last (newL P r rs) 0 in let E:=(2*S P+2)%nat in
 scanned d r rs ->
 (s<=2*LpN (S P))%N -> Z.of_N G-Z.of_N (bOf (S P) s)=r ->
 exists Bs a b h rho m,
 Crosses P s n G (gapsOf P rs++[L]) Bs a b h /\
 mergeB (S P) a b h (dtsN P)=Some (E,rho,m) /\
 left_labels P rs r s n Bs /\
 3*Z.of_N rho+Z.of_N m+3=(128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true /\
 psi (FE E tE) rho=128*4^Z.of_nat P*x+PEc (S P) (KR P) true.
Proof.
 intros P L x E ((D & K4 & Paid) & M & _) S0 R.
 destruct D as (HP & _ & Cl & LO & _ & Gap & HD & _ & B & D0 & DM & _ & _ & _ & J).
 destruct (tested_cross _ _ _ _ _ _ L K4 LO Gap Paid J) as (V & Q & X & Z0 & _).
 unfold lastPaid in M. fold P in Q,X,M,Z0,V,D0,DM,HP,B. fold x in X,M,Z0.
 assert (Band:0<=dD0 d+4*x<=4^Z.of_nat P) by (clear - LO D0 DM Z0;lia).
 rewrite <-R in V.
 pose proof (pattern_merge (dcl d) Cl P K4 (KR P) (dD0 d) eq_refl HD B (gapsOf P rs) s n G S0 V) as U.
 cbv zeta in U. rewrite R,Q,X in U.
 destruct (U Band M) as (Bs & a & b & rho & m & Y & O & I0 & A & Z1).
 exists Bs,a,b. eexists. exists rho,m.
 exact (conj Y (conj O (conj Z1 (conj I0 A)))).
Qed.
