From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e35_kap lin3e36_res lin3e17_any lin3e136_gap.
Import ListNotations.
From L3 Require Import lin3e17_law lin3c3_marker lin3e197_turn lin3e93_sweep lin3e205_turn lin3e38_lvk lin3e203_ret lin3e209_supply lin3e36_resK lin3e89_arr lin3e89_pop.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma low_room ka nn a : 3<=ka -> fitsK ka nn -> a+2<=nn ->
 (roomK ka a + 2 <= 10 * lin3e93_sweep.p4 (S (P0K ka)))%Z.
Proof.
 intros K F A.
 destruct (pair_facts ka nn a K F A) as (_ & _ & _ & _ & _ & M & _).
 pose proof (fZ_pow ka K) as E. unfold fZ in E.
 replace (P0K ka+2) with (S (S (P0K ka))) in E by lia.
 rewrite <-p4_eq,base_scale in E.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as T. rewrite <-p4_eq in T.
 pose proof (lin3e17_law.LpN_Z (P0K ka)) as D. rewrite <-p4_eq in D.
 unfold KzK,dZK,pZ in M. unfold roomK,pZ. lia.
Qed.
Lemma large_token p v : 10<=p -> (lin3e93_sweep.p4 (S (tsize p))<=Z.of_nat v)%Z ->
 (10*lin3e93_sweep.p4 (S p) + power (2*p+3) <= Z.of_nat v)%Z.
Proof.
 intros H B. eapply Z.le_trans;[|exact B]. unfold power,tsize. rewrite !p4_eq.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S p)) (Z.of_nat (2*p+3+3)) ltac:(lia) ltac:(lia)) as D.
 pose proof (Z.pow_le_mono_r 4 (Z.of_nat (S (S (2*p+3+3)))) (Z.of_nat (S (3+(S p+S (2*p+3))))) ltac:(lia) ltac:(lia)) as T.
 rewrite (p4S (S (2*p+3+3))), (p4S (2*p+3+3)) in T. pose proof (p4pos (S p)). lia.
Qed.
Definition gapNext ka a v := Z.to_nat (Z.of_nat v-2-roomK ka a).
Definition atNext ka a v l r :=
 cfgR l (Z.to_nat (nA ka a)) (lin3k_phi.enc (phiO (2*P0K ka+3) (Z.to_nat (sA ka a))))
   (tc t1 *> [S0]^^(gapNext ka a v) *> mk6 *> r).
Theorem next_pair ka nn a v :
 3<=ka -> fitsK ka nn -> a+2<=nn ->
 (lin3e93_sweep.p4 (S (tsize (P0K ka)))<=Z.of_nat v)%Z ->
 (power (2*P0K ka+3)<=Z.of_nat (gapNext ka a v))%Z /\
 forall l r, input ka (i0K ka + a) v l r -[tm]->+ atNext ka a v l r.
Proof.
 intros K F A V.
 pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (low_room ka nn a K F A) as T.
 pose proof (large_token (P0K ka) v ltac:(lia) V) as U.
 pose proof (p4_Lp (P0K ka)) as L.
 pose proof (p4pos (2*P0K ka+3+3)) as M. unfold power in *.
 split; [unfold gapNext;lia|].
 intros l r. unfold input,atNext.
 apply (pop_arr ka nn a l [2;v] [Tp] r (v-2) (gapNext ka a v) (mk6 *> r) K F A).
 - repeat constructor;lia.
 - reflexivity.
 - apply peel. lia.
 - unfold gapNext; lia.
Qed.
