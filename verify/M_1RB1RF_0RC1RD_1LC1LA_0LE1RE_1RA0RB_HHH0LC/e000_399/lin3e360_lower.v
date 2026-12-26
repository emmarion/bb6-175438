From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e21_res lin3e35_kap lin3e36_res lin3e78_old lin3e196_balance.
Import ListNotations.
From L3 Require Import lin3e36_ar lin3e196_short lin3e17_val lin3e205_arrival lin3e89_arr lin3e91_irr lin3e213_train lin3e360_gap lin3e214_end lin3e93_sweep.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma cost_lead ka i a : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 (i+2=i0K ka+a)%nat -> atV ka i+1000<=KzK ka a.
Proof.
 intros H J I.
 assert (T:strength ka (S i)=2*Z.of_N (GK ka (S i))+138*Z.of_N (lK ka)+38).
 { unfold strength. rewrite (o_sZ ka (S i) H),(GKZ ka H). unfold Gz. ring. }
 pose proof (gk_GK ka H (S i) 1) as A. cbn [gk] in A.
 replace (S i+1)%nat with (i0K ka+a)%nat in A by lia.
 apply (f_equal Z.of_N) in A. rewrite N2Z.inj_add,N2Z.inj_mul in A.
 change (Z.of_N 16) with 16 in A.
 pose proof (dZ ka H) as D. unfold dz in D.
 pose proof (PZ ka H). pose proof (lZ ka H). pose proof (gap_range _ _ H J).
 unfold atV,KzK,pZ,dZK,gZ. lia.
Qed.
Lemma value_identity ka i :
 let z:=p4 (P0K ka) in
 15*(arriveV ka i+p4 (S (baseE ka)))=
   22*(16*z*(16*z))-480*z*atV ka i-112.
Proof.
 intro z. set (p:=P0K ka) in *.
 assert (A:p4 (baseE ka)=64*z*z).
 { replace (baseE ka) with (3+(p+p))%nat by (unfold baseE,p;lia).
   rewrite !p4plus. change (p4 3) with 64. unfold z. ring. }
 unfold arriveV,delta. fold p. rewrite absI_aff,dtsN_length.
 pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite <-!p4_eq in D |- *. rewrite (fourS p),fourS,A. fold z in D |- *.
 ring_simplify in D. ring_simplify. lia.
Qed.
