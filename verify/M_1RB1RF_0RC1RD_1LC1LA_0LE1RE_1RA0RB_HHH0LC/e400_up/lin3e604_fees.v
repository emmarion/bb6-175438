From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e111_item lin3e130_cy lin3e472_room lin3e196_num lin3e196_train lin3e395_pieces lin3e456_cap lin3e456_fit lin3e456_mar lin3e472_cost lin3e51_vseg lin3e216_room lin3e107_cfold lin3e140_gap lin3e455_op lin3e604_parts lin3e604_table lin3e83_law lin3e459_join lin3e91_chain lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Transparent lin3e196_num.landing lin3e196_train.budget lin3e196_train.dead.
Local Opaque p4.
Lemma payment_cap m b p : Nat.odd m=true -> (sweep_size m<=p)%nat ->
 budget m b+Z.of_nat (olen1 (dead m b))<=1048576*p4 p.
Proof.
 intros O P. unfold sweep_size in P.
 pose proof (linear_p4 p ltac:(lia)) as L.
 pose proof (train_size p 0 (S (S (shortP m))) ltac:(lia) ltac:(lia)) as T.
 assert (E:scale m^2<=p4 p).
 { rewrite <-scale_square,<-p4_eq. apply compare_p4. lia. }
 pose proof (upper_tA m O) as A. pose proof (gap_cap m b) as G.
 destruct (landing_bound m b O) as (F & D & _).
 unfold lin3e196_num.landing in D. rewrite scale_square in D.
 assert (C:Z.of_nat (N.to_nat (Z.to_N (gd2L m b)))<=p4 p).
 { destruct (Z_le_dec 0 (gd2L m b)) as [J|J].
   - rewrite N_nat_Z,Z2N.id by exact J. lia.
   - assert (Z.to_N (gd2L m b)=0%N) by lia. rewrite H. change (0<=p4 p). lia. }
 unfold budget,dead. cbn [olen1]. rewrite dtsN_dseg. lia.
Qed.
Lemma last_price g : 3*Z.of_nat g=14-tokJ 6 7844 2 ->
 Z.of_nat (olen1 (lastA 6 g))<=charge.
Proof.
 intro H. pose proof (singleton_price _ (XO (lastA 6 g))
    (proj2 (proj2 low_price)) (actual_class g H)) as B.
 cbn [ilen ilen1] in B. rewrite Nat.add_0_r in B. exact B.
Qed.
Local Opaque charge lastA budget dead tokJ.
Lemma paid_price g : 3*Z.of_nat g=14-tokJ 6 7844 2 -> paid6 g<=charge+charge.
Proof.
 intro H. unfold paid6. apply Z.add_le_mono;[|exact (last_price g H)].
 exact (payment_cap 3 (Fb1R 3) finalQ eq_refl ltac:(rewrite sweep_size6;unfold finalQ;lia)).
Qed.
