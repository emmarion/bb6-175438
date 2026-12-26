From BusyCoq Require Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3e35_kap lin3e36_res lin3b1_jump lin3e82_word.
Import ListNotations.
From L3 Require Import lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk lin3e197_span lin3e216_room lin3e213_train lin3e356_width lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap lin3e361_train lin3e361_merge lin3e483_gap lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem retreat ka i c y :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> (p4 (S (baseE ka))<=Z.of_nat y)%Z ->
 exists j g t, birth_cost (P0K ka) j /\ j<=4 /\
 Z.of_nat g=rebate ka i y j /\ Z.of_nat t=sentE ka (i+2) j /\
 (6000*p4 (P0K ka)<=Z.of_nat g)%Z /\
 short_space (PK ka) g /\
 forall l b r, input ka (i+2) y l (lin3e197_span.behind (baseE ka) b r) -[tm]->+
 near (PK ka) g (ls l [2;t]) b r.
Proof.
 intros K J B Y L. pose proof (PZ ka K) as Pg. pose proof (lZ ka K) as Lg.
 assert (Q:10<=P0K ka) by lia.
 assert (A:(startCost ka<=Z.of_nat y)%Z).
 { eapply Z.le_trans;[|exact L]. unfold startCost. apply compare_p4. unfold baseE,PbK. lia. }
 destruct (lin3e205_pair.pair ka (i+2) y K ltac:(lia) A) as (j & X & n & Bj & C & Len & E & Path).
 pose proof (arrival_width _ _ _ _ _ _ Path) as W.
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
 destruct (Step 0inf n 0inf) as (t & _ & Price & _).
 exists j,g,t. split;[exact Bj|]. split;[exact C|]. split;[exact (proj2 F)|].
 split.
 { pose proof (shift_gap ka (i+2) j y K ltac:(lia) C A) as Eq.
   fold G in Eq. unfold sentE,offsetE. fold q. unfold I in Price.
   cbn [kT tlen tc length] in Price. lia. }
 split;[exact (proj1 F)|]. split.
 - split;[exact H|]. split;[pose proof (four_pos (P0K ka));lia|].
   rewrite (proj2 F),<-P. exact U.
 - intros l b r. eapply progress_evstep_trans;[exact (Path _ _)|].
   destruct (Step l n (mk6 *> lin3e197_span.behind q b r)) as (t' & Run & Zt & _).
   replace t' with t in Run by lia. rewrite Nat2N.id in Run.
   assert (Eq:Z.to_nat (- (I + Z.of_nat 0 * p4 (S q) + bk q 0))=g).
   { unfold g,rebate,I. fold G q. f_equal. ring. }
   rewrite Eq in Run.
   replace (q-1) with (PK ka) in Run by lia.
   unfold arrival4,near. fold G q.
   destruct (W0_facts (PK ka) ltac:(lia)) as (_ & _ & _ & E0 & _).
   rewrite E0,<-P. exact Run.
Qed.
