From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e35_cst.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Import ListNotations.
From L3 Require Import lin3e35_kap lin3e212_merge lin3e36_resK lin3e213_pair lin3e115_entry lin3e92_crossz lin3e92_inv lin3e35_size lin3e220_merge lin3m2_ahalf lin3e220_choice lin3e38_cyc lin3e222_guard lin3e222_child lin3e221_blocks lin3e221_cross lin3e221_place lin3e221_full lin3e221_loop lin3e222_values.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition produced ka i t :=
 gapAfter ka (i+4) (S t) (countM ka (i+2) (S (2+t))).
Lemma computed_gap ka i t :
 3<=ka -> enables ka (i+2) (S t) -> enables ka (i+4) (S t) ->
 Z.of_nat (produced ka i t)=cycleGap ka i (2+t).
Proof.
 intros K (V & C) (U & D).
 change (valOK ka (i+2) (S (2+t))) in V.
 destruct (remT_range ka K (i+2) (S (2+t)) (Nat.le_trans 2 (2+t) (S (2+t)) ltac:(lia) ltac:(lia))
   ltac:(unfold expOK,valOK in *;lia) C) as (A & _).
 assert (Y:(0<=remT ka (i+2) (S (2+t)))%Z) by lia.
 pose proof (carry_funds _ _ _ K Y) as F.
 destruct (remT_range ka K (i+4) (2+S t) ltac:(lia)
   ltac:(unfold expOK,valOK in *;lia) D) as (B & _).
 destruct (can_place ka (i+4) (S t) _ F ltac:(lia)) as (_ & E).
 unfold produced,cycleGap. rewrite (UK_K ka K).
 unfold sufficient,countM in F. unfold countM,expense,fixedCost in E. unfold countM.
 replace (2+S t) with (S (2+t)) in E by lia.
 unfold gainM in F,E |- *. lia.
Qed.
Lemma next_test ka i t :
 3<=ka -> mergeOK ka i t -> mergeOK ka (i+2) (S t) ->
 enables ka (i+4) (S t) -> mergeOK ka (i+6) (S (S t)) ->
 childOK ka (i+6) (S (S (2+t))) (produced ka i t).
Proof.
 intros K ((_ & C) & V & _) (M & _) P (_ & _ & B).
 apply next_child_test;[exact K|lia|exact V|exact C| |apply computed_gap;assumption].
 replace (S (S (2+t))) with (2+S (S t)) by lia. exact B.
Qed.
Definition olderGap ka g r := WOv (sizeM ka) *> [S0]^^g *> r.
Theorem carry_pair n N k nn t w g l r c :
 let ka:=level n in let b:=basePair ka k in let i:=i6K ka b in let j:=2+t in
 2*S k<=N -> fitsK ka nn -> b+4<=nn ->
 mergeOK ka i t -> childOK ka i j w -> (ccUK ka<=Z.of_nat g)%Z ->
 PairInv n N k t (Placed w) l (olderGap ka g r) c ->
 (0<signedM ka i j w)%Z /\
 exists s m, childNumbers ka i j w s m /\
 c -[tm]->+ ascent ka (pending ka N (S k) l) (blocks ka i t) s m g r.
Proof.
 intros ka b i j J F Y (E & V & B) A G (I & _ & X & W & ->).
 assert (K:3<=ka) by (unfold ka,level;lia).
 fold ka in I,X,W |- *. fold b in X |- *.
 change (4100<=w) in W.
 rewrite (split_pending _ _ _ _ I J). fold b.
 set (L:=pending ka N (S k) l). set (R:=olderGap ka g r).
 pose proof (hl_K ka K) as H.
 destruct (cross_all ka nn b t L (trainS (PK ka) (N.of_nat w) R)
   (6*LpN (PK ka)) K F Y X E ltac:(clear - H;lia)) as (Z0 & S1 & U & D & P).
 replace (6*LpN (PK ka)+2)%N with (N.of_nat (6*Lp (PK ka)+2)) in P
   by (rewrite LpN_eq;lia).
 fold i j in Z0,S1,U,D,P.
 destruct (regular_merge ka i j L (blocks ka i t) w R _ _ K ltac:(unfold j;lia)
   V B W Z0 S1 U D) as (rho & m & M & T).
 destruct (frozen_carry ka i j w rho m g L (blocks ka i t) r K W M A G) as (O & s & x & C & Q).
 split;[exact O|]. exists s,x. split;[exact C|].
 exact (progress_trans _ _ _ _ P (progress_trans _ _ _ _ T Q)).
Qed.
