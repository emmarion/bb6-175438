From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
Import ListNotations.
From L3 Require Import lin3e17_law lin3e213_train lin3e361_train lin3e364_cost lin3e89_tokj lin3e83_law lin3e92_inv lin3e92_crossz lin3e484_both lin3e484_place lin3e485_same lin3e364_value lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition left_over ka i := (KRv ka+6-tokJ ka i 2)/3.
Definition clock_at ka :=
 let q:=PK ka in let x:=4^Z.of_nat q in let g:=left_over ka 6 in
 let v:=4*x-3*Z.of_nat q-12-g in
 let z:=v+(if Nat.even (Z.to_nat ((-v) mod 4)) then 0 else 6) in
 (15*g+45*Z.of_nat q+109+x*(160-1920*(z+2)+11776*x))/15.
Definition price_at_pair ka i :=
 let q:=PK ka in
 KRv ka-4*left_over ka i+8*((4^Z.of_nat (S q)-1)/3)-3*Z.of_nat q-4.
Definition reserve10 ka := Z.to_nat (clock_at ka-1-price_at_pair ka 8).
Lemma balance_num ka i : (3<=ka)%nat -> left_over ka i=remT ka i 2.
Proof. intro K. unfold left_over,remT. rewrite KRv_eq by exact K. reflexivity. Qed.
Lemma charge_num ka i : (3<=ka)%nat -> price_at_pair ka i=charge_at ka i.
Proof.
 intro K. unfold price_at_pair,charge_at. rewrite (balance_num _ _ K),KRv_eq by exact K.
 pose proof (lin3e17_law.LpN_Z (PK ka)). lia.
Qed.
Lemma clock_div I g q x z :
 15*I=15*g+45*q+109+x*(160-1920*(z+2)+4096*x+7680*x) ->
 (15*g+45*q+109+x*(160-1920*(z+2)+11776*x))/15=I.
Proof.
 intro T. rewrite <- (Z.div_mul I 15 ltac:(lia)) at 1.
 f_equal. ring_simplify in T. ring_simplify. lia.
Qed.
Theorem counter_num ka : (6<=ka)%nat -> clock_at ka=start_count ka.
Proof.
 intro K. assert (H:(3<=ka)%nat) by lia.
 pose proof (proj2 (rem_amount ka 6 K ltac:(lia))) as (L & _).
 pose proof (kap_K ka H) as B.
 assert (Q:(1<=PK ka)%nat) by (unfold PK;lia).
 pose proof (train_ledger (PK ka) (gap_at_six ka) Q B) as T.
 assert (E:Z.of_nat (gap_at_six ka)=remT ka 6 2) by (unfold gap_at_six;lia).
 assert (J:headI (PK ka) (gap_at_six ka)=
   4*4^Z.of_nat (PK ka)-3*Z.of_nat (PK ka)-12-remT ka 6 2).
 { unfold headI. rewrite (proj1 (old_word _ Q)),B,E,fourS,p4_eq. lia. }
 cbv zeta in T. rewrite E,J,!p4_eq in T.
 unfold clock_at,start_count. rewrite (balance_num _ _ H). cbv zeta.
 exact (clock_div _ _ _ _ _ T).
Qed.
Lemma payment ka : (6<=ka)%nat ->
 29*p4 (tailSize (PK ka))<=start_count ka ->
 (4096<=Z.to_nat (start_count ka))%nat /\
 Z.of_nat (Z.to_nat (start_count ka))-1=charge_at ka 8+Z.of_nat (reserve10 ka) /\
 28*p4 (tailSize (PK ka))<=Z.of_nat (reserve10 ka).
Proof.
 intros K L. unfold reserve10. rewrite (counter_num _ K),charge_num by lia.
 exact (long_price ka 8 _ K ltac:(lia) L).
Qed.
