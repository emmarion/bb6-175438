From L3 Require lin3e214_end.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap lin3e36_res.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e38_lvk lin3e197_turn lin3e213_train lin3e208_value lin3e205_pair lin3e205_arrival lin3e360_gap lin3e360_pair lin3e136_gap lin3e360_lower lin3e360_head lin3e483_price lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition rebate ka i y j :=
 (Z.of_nat (gap4 ka (i+2) y j)-arriveV ka (i+2)-bk (baseE ka) 0)%Z.
Lemma amplify_difference (a b x y t z v:Z) :
 (0<=z -> 15*(a+t)=v-480*z*x-112 -> 15*(b+t)=v-480*z*y-112 ->
  200<=y-x -> 6400*z<=a-b /\ (4*(y-x)<=z -> a-b<=8*z*z))%Z.
Proof.
 intros P A B D.
 assert (G:(a-b=32*z*(y-x))%Z) by (ring_simplify in A; ring_simplify in B; ring_simplify; lia).
 rewrite G. split.
 - replace (6400*z)%Z with (32*z*200)%Z by ring. apply Z.mul_le_mono_nonneg_l;lia.
 - intros L. replace (32*z*(y-x))%Z with (8*z*(4*(y-x)))%Z by ring.
   apply Z.mul_le_mono_nonneg_l;lia.
Qed.
Lemma jump_amount ka i : 3<=ka -> i+3<=i0K ka ->
 let z:=p4 (P0K ka) in
 (6400*z<=arriveV ka i-arriveV ka (i+2) /\
  (arriveV ka i-arriveV ka (i+2)<=8*z*z))%Z.
Proof.
 intros K J z. destruct (strength_jump ka i K J) as (L & U).
 pose proof (four_pos (P0K ka)) as P.
 destruct (amplify_difference _ _ _ _ _ _ _ ltac:(exact (Z.lt_le_incl _ _ P)) (value_identity ka i) (value_identity ka (i+2)) L) as [A B].
 split;[exact A|]. exact (B U).
Qed.
Lemma rebate_bounds ka i c y j :
 3<=ka -> i+3<=i0K ka -> birth_cost (P0K ka) c ->
 Z.of_nat y=sentE ka i c -> j<=4 ->
 let z:=p4 (P0K ka) in
 (6000*z<=rebate ka i y j /\
   (4*rebate ka i y j<=p4 (baseE ka)))%Z.
Proof.
 intros K J B Y C z. pose proof (PZ ka K). pose proof (lZ ka K).
 pose proof (sent_band ka i c K ltac:(lia) B) as S0.
 destruct (jump_amount ka i K J) as (D & F).
 pose proof (offset_upper ka (i+2) j K ltac:(lia) C) as U.
 pose proof (lin3e38_lvk.p4_lin (P0K ka) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (high_value ka i K ltac:(lia)) as V. rewrite fourS in V.
 assert (A:startCost ka=(64*p4 (P0K ka))%Z).
 { unfold startCost,PbK. rewrite !base_scale,fourS. ring. }
 pose proof (four_pos (S (baseE ka))).
 pose proof (shift_gap ka (i+2) j y K ltac:(lia) C ltac:(lia)) as G.
 pose proof (offh3 (baseE ka) 0 ltac:(lia)) as O. cbn [Z.of_nat] in O.
 pose proof (cw0_le (baseE ka-1) ltac:(unfold baseE;lia)).
 assert (X:p4 (baseE ka)=(64*z*z)%Z).
 { replace (baseE ka) with (3+(P0K ka+P0K ka)) by (unfold baseE;lia).
   rewrite !lin3e214_end.p4plus. change (p4 3) with 64%Z. unfold z. ring. }
 unfold offsetE in U. unfold rebate,bk.
 assert (M:(Z.of_nat (baseE ka)<=z)%Z) by (unfold baseE,z;lia).
 unfold z in *. split;[lia|].
 assert (W:(5000*p4 (P0K ka)<=8*p4 (P0K ka)*p4 (P0K ka))%Z) by (rewrite Z.mul_comm with (n:=5000%Z); rewrite (Z.mul_comm (8*p4 (P0K ka))%Z);apply Z.mul_le_mono_nonneg_l;lia). lia.
Qed.
