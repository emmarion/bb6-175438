From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e36_resK lin3e213_train lin3e354_birth lin3e208_value lin3e360_gap lin3e89_e83 lin3e89_climb lin3e483_price lin3e483_uniform lin3e484_form lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e9_unit lin3e9_inv lin3e484_tag lin3e480_prices lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition amount ka i := (sArr45 ka i+nArr15 ka i+90)/15.
Lemma aligned_amount ka a nn : (3<=ka)%nat -> fitsK ka nn -> (a+2<=nn)%nat ->
 amount ka (i0K ka+a)=tok1 ka (i0K ka+a).
Proof.
 intros K F A. pose proof (tok1_45 ka nn K F a A).
 destruct (arr_e83 ka a K) as (X & Y & _). unfold amount. lia.
Qed.
Lemma pre_amount ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 amount ka i=early_amount ka i /\ p4 (S (baseE ka))<=amount ka i.
Proof.
 intros K J. pose proof (early_source ka i K J).
 assert (P:(1<=P0K ka)%nat) by (unfold P0K;lia).
 destruct (born (P0K ka) P) as (c & B & _).
 pose proof (sent_band ka i c K J B) as A.
 rewrite (birth_round _ _ P B) in A. fold (early_amount ka i) in A.
 pose proof (high_value ka i K J). pose proof (four_pos (S (P0K ka))). unfold amount. lia.
Qed.
Lemma rem_amount ka i : (6<=ka)%nat -> (2<=i<=2*ka)%nat ->
 KR (PK ka)+6-3*remT ka i 2=tokJ ka i 2 /\ RangeZ (PK ka) (remT ka i 2).
Proof.
 intros K I. assert (H:(3<=ka)%nat) by lia.
 assert (E:expOK i 2) by (unfold expOK;lia).
 pose proof (tok_div3 ka H i 2 ltac:(lia) E).
 split;[lia|]. apply (rem_range ka H _ (tokJ ka i 2));[lia| |].
 - exact (proj1 (early_price ka i 2 K ltac:(lia) (proj2 I) E)).
 - exact (tok_ub ka H i 2 ltac:(lia) E).
Qed.
Lemma fee_rem ka i :
 (6<=ka)%nat -> (S i<=i0K ka)%nat ->
 15*remT ka (i+2) 2=15*(amount ka i-2-room_at ka (i+2))-fee15 ka (i+2).
Proof.
 intros K J. assert (H:(3<=ka)%nat) by lia.
 assert (I:(2<=i+2<=2*ka)%nat) by (unfold i0K in J;pose proof (Nat.Div0.mul_div_le ka 2);lia).
 pose proof (proj1 (rem_amount ka (i+2) K I)) as D.
 pose proof (early_source ka i H J). rewrite (proj1 (pre_amount ka i H J)).
 destruct (all_indices ka (i+2) H) as (A & _ & T).
 pose proof (tok2_alg ka i ltac:(lia)) as U.
 replace (S (S i)) with (i+2)%nat in U by lia. rewrite KR_val in D by exact H. lia.
Qed.
