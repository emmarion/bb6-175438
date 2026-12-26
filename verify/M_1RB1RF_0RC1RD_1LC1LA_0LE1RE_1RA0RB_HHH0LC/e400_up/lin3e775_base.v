From BusyCoq Require BB62 Helper TM.
From L3 Require lin3s3_fdesc.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val lin3e27_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_merge lin3e774_switch.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e775_drop.
Local Open Scope Z_scope.
Definition lowAim q a G := Z.of_N (bOf (S q) a)+Cw (S q) false-Z.of_N (G-2).
Definition label (a b:N) := 6+3*Z.of_N a+Z.of_N b.
Lemma low_word q w : okG w -> length w=S q -> (1<=idx w)%N ->
 let a:=(idx w+1)%N in
 (2<=a<=LpN (S q))%N /\
 enc (phiO (S q) (N.to_nat a))=reg false w /\
 Ev w=Z.of_N (bOf (S q) a)+Cw (S q) false.
Proof.
 intros K L I a. destruct (okG_blk w K) as (_ & B & E). rewrite L in B,E.
 assert (D:(2<=a<=LpN (S q))%N) by (unfold a;lia).
 split;[exact D|]. split.
 - pose proof (proj1 (reg_phi _ false _ K L I)) as R.
   rewrite (proj1 (phiFN_O _ _)) in R. exact R.
 - pose proof (entry_Ev (S q) a (Z.of_N (bOf (S q) a)) 0) as F.
   rewrite (proj2 (N.ltb_ge _ _) (proj2 D)) in F. cbv zeta in F.
   replace (a-1)%N with (idx w) in F by (unfold a;lia).
   specialize (F I B ltac:(lia)). rewrite E in F. lia.
Qed.
Lemma low_represent q a G : (2<=a<=LpN (S q))%N ->
 exists w, okG w /\ length w=S q /\ (1<=idx w)%N /\ (idx w+1=a)%N /\
 enc (phiO (S q) (N.to_nat a))=reg false w /\ aim w G=lowAim q a G.
Proof.
 intro H. set (w:=blkN (S q) (a-1)).
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=S q) by apply blkN_length.
 assert (E:idx w=(a-1)%N) by (apply idx_blkN;lia).
 assert (I:(1<=idx w)%N) by lia.
 destruct (low_word q w K L I) as (_ & Reg & V).
 replace (idx w+1)%N with a in Reg,V by lia.
 exists w. split;[exact K|]. split;[exact L|]. split;[exact I|].
 split;[lia|]. split;[exact Reg|]. unfold aim,lowAim. lia.
Qed.
Lemma descent_gap q a G :
 (1<=q)%nat -> (6<=G)%N ->
 Z.of_N G-Z.of_N (bOf (S q) a)=reserve q (lowAim q a G).
Proof.
 intros H B. unfold reserve,lowAim. rewrite low_correction by lia. lia.
Qed.
Definition pos q a b G n l rr :=
 cfgR l (N.to_nat b) (enc (phiO (S q) (N.to_nat a)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Definition freshAt q n T v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) 2 (reg true (childWord q))
    (tc t1 *> [S0]^^(Z.to_nat (reserve q T)) *> trainR (map N.to_nat (dtsN n)) rr).
Theorem low_descent q a b G n :
 (1<=q)%nat -> (a<=2*LpN (S q))%N -> (6<=G)%N ->
 0<=reserve q (lowAim q a G) ->
 forall l rr,pos q a b G n l rr -[tm]->* freshAt q n (lowAim q a G) (label a b) l rr.
Proof.
 intros H B D U l rr. pose proof (descent_gap q a G H D) as V.
 pose proof (flevel_bOf (S q) a G ltac:(lia) ltac:(lia)) as E.
 pose proof (proj2 (lin3s3_fdesc.flevel_spec (S q) t1 a G _ l (N.to_nat b)
   (trainR (map N.to_nat (dtsN n)) rr) (or_intror eq_refl) ltac:(lia) B E)) as R.
 replace (S q-1)%nat with q in R by lia. rewrite child_entry in R by lia.
 unfold pos,freshAt,label.
 replace (Z.to_nat (6+3*Z.of_N a+Z.of_N b)) with (6+3*N.to_nat a+N.to_nat b)%nat by lia.
 replace (Z.to_nat (reserve q (lowAim q a G))) with (N.to_nat (G-bOf (S q) a)) by lia.
 exact R.
Qed.
