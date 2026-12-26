From BusyCoq Require Helper.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk lin3e216_room lin3e213_train lin3e356_width lin3e354_birth lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap lin3e483_gap lin3e483_uniform lin3e484_tag lin3e484_both lin3e486_wipe lin3e484_pre lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem pre_wipe ka i l r :
 3<=ka -> i+3<=i0K ka ->
 wipe_to ka (i+2) (Z.to_nat (amount ka i)) l r (before_child ka (i+2) l r).
Proof.
 intros K J.
 assert (P0:1<=P0K ka) by (unfold P0K;lia).
 destruct (born (P0K ka) P0) as (c & B & _).
 set (y:=Z.to_nat (amount ka i)).
 destruct (pre_amount ka i K ltac:(lia)) as (Y0 & L0).
 assert (Y:Z.of_nat y=sentE ka i c).
 { rewrite (birth_round _ _ P0 B). fold (early_amount ka i).
   unfold y. pose proof (four_pos (S (baseE ka))). lia. }
 assert (L:(p4 (S (baseE ka))<=Z.of_nat y)%Z) by lia.
 pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (Q:10<=P0K ka) by lia.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 destruct (pair_wipe ka (i+2) y K ltac:(lia) A) as (j & X & n & Bj & C & Len & E & Path).
 assert (Small:3<=y).
 { pose proof (lin3e38_lvk.p4_lin (S (baseE ka)) ltac:(unfold baseE;lia)) as Z.
   rewrite <-p4_eq in Z. unfold baseE in *. lia. }
  pose proof (arrival_width _ _ _ _ _ _ (fun l r => Path l r [2;y] [Tp] r
   ltac:(repeat constructor;lia) eq_refl (peel _ _ Small))) as W.
 destruct (rebate_bounds _ _ _ _ _ K J B Y C) as (D & U).
 set (q:=baseE ka). set (G:=gap4 ka (i+2) y j) in *.
 set (I:=(arriveV ka (i+2)-Z.of_nat G)%Z).
 set (g:=Z.to_nat (rebate ka i y j)).
 assert (P: q=S (PK ka)) by (unfold q,baseE,PK;lia).
 assert (H:10<=PK ka) by (unfold PK;lia).
 assert (F:(6000*p4 (P0K ka)<=Z.of_nat g /\ Z.of_nat g=rebate ka i y j)%Z)
   by (unfold g;pose proof (four_pos (P0K ka));lia).
 assert (M:Rep (K1,[0],q,I) X (N.of_nat G)).
 { split;[intro R;subst X;cbn in Len;lia|]. split;[exact Len|].
   split;[reflexivity|]. unfold I,Eh. cbn [hv]. lia. }
 assert (V:(12*Z.of_nat q<=arriveV ka (i+2))%Z).
 { pose proof (high_value ka (i+2) K ltac:(lia)) as T.
   pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as S0.
   rewrite <-p4_eq in S0. unfold q,baseE. lia. }
 assert (T:(I+bk q 0<=0)%Z).
 { unfold rebate in D. fold G q in D. unfold I. pose proof (four_pos (P0K ka)). lia. }
 assert (R:12*q<=G).
 { pose proof (offh3 q 0 ltac:(lia)). pose proof (four_pos (S q)). unfold bk,I in T. lia. }
 destruct (backoff K1 0 q I X (N.of_nat G) ltac:(discriminate) ltac:(lia) M
  ltac:(unfold I;lia) ltac:(lia) ltac:(lia)) as (_ & Step).
 destruct (Step l n (mk6 *> r)) as (t & Run & Price & _).
 assert (Val:Z.of_nat t=sentE ka (i+2) j).
 { pose proof (shift_gap ka (i+2) j y K ltac:(lia) C A) as Eq.
   fold G in Eq. unfold sentE,offsetE. fold q. unfold I in Price.
   cbn [kT tlen tc length] in Price. lia. }
 assert (Nt:Z.to_nat (amount ka (i+2))=t).
 { rewrite (proj1 (pre_amount ka (i+2) K ltac:(lia))). unfold early_amount.
   rewrite <-(birth_round _ _ P0 Bj),<-Val,Nat2Z.id. reflexivity. }
 pose proof (proj1 (retreat_rem ka i c y j K J B Y L Bj)) as Exact.
 intros Xs W0 r0 HK HW HR.
 eapply progress_evstep_trans;[exact (Path _ r Xs W0 r0 HK HW HR)|].
 rewrite Nat2N.id in Run.
 assert (Eq:Z.to_nat (- (I + Z.of_nat 0 * p4 (S q) + bk q 0))=g).
 { unfold g,rebate,I. fold G q. f_equal. ring. }
 rewrite Eq in Run.
 replace (q-1) with (PK ka) in Run by lia.
 destruct (W0_facts (PK ka) ltac:(lia)) as (_ & _ & _ & E0 & _).
 unfold before_child,arrival4. rewrite E0,Nt,<-Exact. exact Run.
Qed.
