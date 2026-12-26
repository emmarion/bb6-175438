From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e17_val lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e133_foldv.
Import ListNotations.
From L3 Require Import lin3e51_sweepv lin3e683_rank lin3e683_wake lin3e216_room lin3e683_item lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4.
From L3 Require Import lin3k_phi lin3e758_cash lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
From L3 Require Import lin3e133_vlife lin3e758_atom lin3e758_cost lin3e758_width lin3e758_floor lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque rank vmk vtrain vend vendV vfrzW vfrzV.
Lemma wake_low s : valid s -> canStart s -> (-11*cash s<=delta s)%Z.
Proof.
 destruct s as [[[k hd] q] I]. intros V B.
 pose proof (proj2 (valid_bound _ _ _ _ V) B). pose proof (rank_base k hd q I).
 cbn [delta snd]. lia.
Qed.
Lemma frozen_cost s p g n v t :
 valid s -> canStart s -> rank s<=rank v -> rank v<rank t -> p<=rank t ->
 atom v g t -> (Z.of_nat n<=68*p4 p+Z.of_N g)%Z -> expense s n t.
Proof.
 intros V B A H P [_ F] L. pose proof (wake_low s V B).
 pose proof (cash_gain _ _ H).
 assert (Z0:(p4 p<=cash t)%Z) by (apply compare_p4;exact P).
 assert (D:(cash s<=cash v)%Z) by (apply compare_p4;exact A).
 unfold expense. pose proof (cash_pos s). lia.
Qed.
Theorem frozen_B_cost s p g t :
 valid s -> vobjW s (ZO (OB p g))=Some t -> expense s (length (fzBL p (N.to_nat g))) t.
Proof.
 intros A H. cbn [vobjW] in H.
 destruct (vfrzW s p g) as [u|] eqn:E;[|discriminate].
 destruct (vtrain u (dtsN (pW s p))) as [v|] eqn:D;[|discriminate].
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (vfrzWC_ok s p g u E W G R 0inf 0 0inf)
   as (X & Y & a & Rep0 & _). exists X,Y. exact Rep0. }
 pose proof (train_rank _ _ _ D) as T. rewrite dtsN_length in T.
 pose proof (wake_W _ _ _ _ E). pose proof (end_rank _ _ _ _ H). pose proof (debit_W s p).
 exact (frozen_cost s p (g-bnW s p)%N _ v t A (floor_W _ _ _ _ E) ltac:(lia) ltac:(lia)
   ltac:(lia) (end_atom _ _ _ _ (train_paid _ _ _ U D) H) (word_price s p g)).
Qed.
Theorem frozen_V_cost s p g t :
 valid s -> 1<=p -> vwordV p s g=Some t ->
 expense s (8*Lp p+4*p+14+N.to_nat g) t.
Proof.
 intros A L H. unfold vwordV in H.
 destruct (vfrzV p s) as [u|] eqn:E;[|discriminate].
 cbn [vobjZ] in H. destruct (vtrain u (dtsN p)) as [v|] eqn:D;[|discriminate].
 assert (U:valid u).
 { destruct A as (W & G & R). destruct (fzV_fzW _ L) as (Y & EY & _).
   destruct (vfrzV_ok p Y L EY 0 s u E W G R 0inf 0 0inf)
   as (X & F & a & Rep0 & _). exists X,F. exact Rep0. }
 pose proof (train_rank _ _ _ D) as T. rewrite dtsN_length in T.
 pose proof (wake_V _ _ _ E). pose proof (v_end_rank _ _ _ H).
 exact (frozen_cost s p g _ v t A (floor_V _ _ _ E) ltac:(lia) ltac:(lia)
   ltac:(lia) (endV_atom _ _ _ (train_paid _ _ _ U D) H) (visible_price p g)).
Qed.
