From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_short lin3e196_born lin3e89_arr lin3e9_inv lin3e115_entry lin3e362_place lin3e362_count lin3e362_room lin3e360_head lin3e364_credit lin3e364_width lin3e364_value lin3e220_merge lin3e220_choice lin3e222_guard lin3e364_low lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma credit_low c g : birth_cost (P0K 6) c -> Z.of_nat g=creditA 6 4 1 c ->
 Z.of_nat g mod 16777216=15924709.
Proof.
 intros B G. rewrite (credit_closed 6 4 1 c ltac:(lia) (le_n 5) B) in G.
 destruct (scale_term (P0K 6) (KzK 6 1-atV 6 4) ltac:(pose proof (PZ 6 ltac:(lia));pose proof (lZ 6 ltac:(lia));lia)) as (k & H).
 rewrite <-Z.mul_assoc in G. rewrite H in G.
 rewrite G, (Z.mul_comm 16777216 k), Z.mul_assoc, Z.mod_add by lia.
 rewrite Z.add_mod by lia. rewrite width_six,fixed_low. reflexivity.
Qed.
Lemma fifteen_low x y k :
 y mod 16777216=15924709 ->
 15*x=15*y+45*62800+109+16777216*k ->
 x mod 16777216=11639192.
Proof.
 intros Y X. pose proof (Z.div_mod y 16777216 ltac:(lia)) as G. rewrite Y in G.
 symmetry. apply (Z.mod_unique _ _ (x - 11639192 - 1118481*(15*(y/16777216)+k+4))); [left;lia|lia].
Qed.
Lemma ledger_low q g :
 (12<=q)%nat -> kap q=(N.of_nat q+2)%N ->
 Z.of_nat g mod 16777216=15924709 -> Z.of_nat q=62800 ->
 independent q g mod 16777216=11639192.
Proof.
 intros Q K G E. pose proof (train_ledger q g ltac:(lia) K) as T. cbv zeta in T.
 match type of T with context [p4 q*?z] =>
   destruct (scale_term q z Q) as (k & A); rewrite A in T end.
 rewrite E in T. exact (fifteen_low _ _ _ G T).
Qed.
Lemma combine_low x y z n t :
 x mod 16777216=1495288 -> y mod 16777216=14889796 ->
 z mod 16777216=11639192 -> Z.of_nat n=62800 ->
 (4100<=Z.to_nat (z-1-y))%nat ->
 x+4-Z.of_nat (Z.to_nat (z-1-y))=t+6*Z.of_nat n+12 ->
 t mod 16777216=4369085.
Proof. intros. lia. Qed.
Lemma apply_low ka a g :
 (3<=ka)%nat -> Z.of_nat (PK ka)=62800 ->
 billM ka (i8K ka a) 3 mod 16777216=1495288 ->
 price10 ka a mod 16777216=14889796 ->
 Z.of_nat g mod 16777216=15924709 ->
 (4100<=rear10 ka a g)%nat ->
 childTest ka (i8K ka a) 3 (rear10 ka a g) mod 16777216=4369085.
Proof.
 intros K E B P G.
 pose proof (ledger_low (PK ka) g ltac:(lia) (kap_K ka K) G E) as I.
 pose proof (child_short ka (i8K ka a) 3 (rear10 ka a g) K) as H.
 intro W. unfold signedM in H. unfold rear10 in W,H |- *.
 exact (combine_low _ _ _ _ _ B P I E W H).
Qed.
Lemma child_bits g :
 Z.of_nat g mod 16777216=15924709 ->
 (4100<=rear10 6 1 g)%nat ->
 childTest 6 (i8K 6 1) 3 (rear10 6 1 g) mod 16777216=4369085.
Proof.
 intro G.
 assert (E:Z.of_nat (PK 6)=62800) by (vm_compute;reflexivity).
 exact (apply_low 6 1 g ltac:(clear;lia) E bill_low price_low G).
Qed.
