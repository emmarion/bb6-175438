From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3r20_jumpc lin3s7_blk lin3e9_unit.
From Coq Require Import List Arith Lia NArith ZArith Bool Znumtheory.
Import ListNotations.
From L3 Require Import lin3e15_cross lin3e503_price lin3e503_base lin3e503_back.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lowerLand P r :=
 let Y:=Y1 P r in let y:=Z.to_N Y in let d:=part y 1 in
 r mod 4=1 /\ RloN P<=r /\ (0<=Y<2*4^Z.of_nat (S P))%Z /\
 (Y mod 4=0)%Z /\ (d=0 \/ d=2) /\
 solvent y 1 (if (d=?0)%N then 3 else 0)%Z (P-1).
Lemma read_word y k w s :
 okS w=okGS w -> okGS w=Some (LpN 1,s) ->
 (okW (above_base y 1 k++w) <-> solvent y 1 (Z.of_N s) k).
Proof.
 intros H A. rewrite <-(enough_iff y 1 s k w A),<-(ordinary y 1 k w H).
 split.
 - intros G. destruct (ok_complete _ G) as (l & r & E). rewrite E. reflexivity.
 - destruct (okS (above_base y 1 k++w)) as [[l v]|] eqn:E;[intro;exact (proj1 (okS_ok _ _ _ E))|discriminate].
Qed.
Lemma return_word y k b : b=pB \/ b=pD ->
 okW (above_base y 1 k++[b]) -> okW (above_base y 1 k++outP b).
Proof.
 intros B A. destruct (ok_complete _ A) as (l & s & I).
 rewrite ordinary in I by (destruct B as [->| ->];reflexivity).
 pose proof (follows y 1 k [b] (outP b) ltac:(destruct B as [->| ->];vm_compute;split;congruence)) as H.
 rewrite I in H.
 rewrite <-(ordinary y 1 k (outP b) ltac:(destruct B as [->| ->];reflexivity)) in H.
 destruct (okS _) as [[m u]|] eqn:E;[exact (proj1 (okS_ok _ _ _ E))|contradiction].
Qed.
Theorem lower_iff P r : (1<=P)%nat -> (LandP P r <-> lowerLand P r).
Proof.
 intro K. unfold LandP,lowerLand. cbv zeta. set (y:=Z.to_N (Y1 P r)).
 replace (lowW y P) with (lowW y (1+(P-1))) by (f_equal;lia).
 rewrite base_split. change (lowW y 1) with [pairOf (part y 1)].
 assert (B:part y 1<4) by (unfold part;apply N.mod_lt;lia).
 split.
 - intros (A & R & C & D & E & u & b & T & F & I & O).
   apply app_inj_tail in T as [<- <-]. split;[exact A|]. split;[exact R|].
   split;[exact (conj C D)|]. split;[exact E|].
   assert (U:part y 1=0 \/ part y 1=2).
   { destruct (N.eq_dec (part y 1) 1), (N.eq_dec (part y 1) 3);try lia;
       first [rewrite e in F|rewrite e0 in F];destruct F;discriminate. }
   split;[exact U|]. destruct U as [Y|Y];rewrite Y in I |- *.
   + exact (proj1 (read_word y (P-1) [pD] 3 eq_refl eq_refl) I).
   + exact (proj1 (read_word y (P-1) [pB] 0 eq_refl eq_refl) I).
 - intros (A & R & [C D] & E & F & I).
   refine (conj A (conj R (conj C (conj D (conj E _))))).
   exists (above_base y 1 (P-1)),(pairOf (part y 1)).
   assert (J:pairOf (part y 1)=pB \/ pairOf (part y 1)=pD)
    by (destruct F as [Y|Y];rewrite Y;[right|left];reflexivity).
   split;[reflexivity|]. split;[exact J|].
   assert (W:okW (above_base y 1 (P-1)++[pairOf (part y 1)])).
   { destruct F as [Y|Y];rewrite Y in I |- *.
     - exact (proj2 (read_word y (P-1) [pD] 3 eq_refl eq_refl) I).
     - exact (proj2 (read_word y (P-1) [pB] 0 eq_refl eq_refl) I). }
   exact (conj W (return_word _ _ _ J W)).
Qed.
