From L3 Require lin3e27_geo lin3e697_power lin3e699_pin lin3e83_law lin3exd_stop lin3exf_root lin3i04_start lin3w13_rootg.
From Coq Require Import Arith NArith ZArith Lia.
Local Open Scope Z_scope.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation lam2 := lin3e27_geo.lam2.
Notation mu := (lin3e27_geo.muL lin3e27_geo.lam2).
Notation paired := lin3e697_power.paired.
Notation N1 := lin3i04_start.N1.
Notation N2 := lin3i04_start.N2.
Notation F4 := (1021*256*1021)%Z (only parsing).
Lemma four_lin k : (7<=k)%nat -> 200*Z.of_nat k+10000<=4^Z.of_nat k.
Proof.
 intro K. induction K as [|k K IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia.
Qed.
Lemma p_big k : (7<=k)%nat -> 1533*Z.of_nat k+76663<=pK k.
Proof. intro K. pose proof (lin3exd_stop.pK_closed k ltac:(lia)). pose proof (four_lin k K). lia. Qed.
Lemma y_small k : Yq k 20 5<2^(98+2*Z.of_nat k).
Proof.
 rewrite lin3exd_stop.Yq_closed. set (u:=4^Z.of_nat k). assert (U:u=2^(2*Z.of_nat k)) by (unfold u;rewrite Z.pow_mul_r by lia;reflexivity).
 assert (U1:1<=u) by (unfold u;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(lia) ltac:(lia));lia).
 rewrite Z.pow_add_r by lia. rewrite <-U. assert (C:2^50*(1479*1021^3)<2^91) by (vm_compute;reflexivity).
 assert (D:87+30*u<=2^7*u) by lia. replace (2^98) with (2^91*2^7) by reflexivity.
 replace (2^50*(1479*1021^3*(87+30*u))) with ((2^50*(1479*1021^3))*(87+30*u)) by ring.
 apply Z.lt_le_trans with (2^91*(87+30*u));[apply Z.mul_lt_mono_pos_r;lia|]. rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact D].
Qed.
Theorem a_big k a ev : (7<=k)%nat -> 0<=a -> lin3exf_root.rwin ev (2^pK k) (lin3exf_root.XR k a) -> 20*Z.of_nat k+1000<=a.
Proof.
 intros K A R. apply lin3exf_root.win_period in R. destruct R as (_ & R). unfold lin3exf_root.XR in R.
 pose proof (lin3w13_rootg.yq_pos k K) as Y. pose proof (y_small k) as Ys. pose proof (p_big k K) as Pb.
 assert (Pm:paired^a<=2^(74*a)) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (Pp:0<paired^a) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
 assert (MN:mu*N1<2^200) by (vm_compute;reflexivity). assert (N2p:1<=N2) by (vm_compute;discriminate).
 assert (Ap:0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 assert (H:2^pK k<2^(200+74*a+(98+2*Z.of_nat k))).
 { replace (2^(200+74*a+(98+2*Z.of_nat k))) with (2^200*(2^(74*a)*2^(98+2*Z.of_nat k))) by (rewrite <-!Z.pow_add_r by lia;f_equal;ring). set (T:=2^pK k) in *. set (Pa:=paired^a) in *. set (Yv:=Yq k 20 5) in *.
   assert (0<2^(74*a)) by (apply Z.pow_pos_nonneg;lia). assert (0<2^(98+2*Z.of_nat k)) by (apply Z.pow_pos_nonneg;lia).
   assert (S1:T<=N2*T) by nia. assert (S2:mu*(Pa*Yv)*N1=(mu*N1)*(Pa*Yv)) by ring.
   assert (S3:Pa*Yv<=2^(74*a)*2^(98+2*Z.of_nat k)) by (apply Z.mul_le_mono_nonneg;lia).
   assert (S4:(mu*N1)*(Pa*Yv)<=(mu*N1)*(2^(74*a)*2^(98+2*Z.of_nat k))) by (apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact S3]).
   assert (S5:(mu*N1)*(2^(74*a)*2^(98+2*Z.of_nat k))<2^200*(2^(74*a)*2^(98+2*Z.of_nat k))) by (apply Z.mul_lt_mono_pos_r;[nia|exact MN]).
   lia. }
 apply Z.pow_lt_mono_r_iff in H;lia.
Qed.
Theorem size_window k Q a ev : (7<=k)%nat -> 1<=Q -> 0<=a ->
 lin3exd_stop.window (2^pK k) (lin3e699_pin.measured k (Z.to_nat Q)) -> lin3exf_root.rwin ev (2^pK k) (lin3exf_root.XR k a) ->
 let C:=2*a+(if ev then 0 else 1) in C+3<=Q<=2*C /\ 2*(8*Z.of_nat k+64)<=C.
Proof.
 intros K Q1 A0 (W1 & W2) R C. pose proof (a_big k a ev K A0 R) as Ab.
 apply lin3exf_root.win_period in R. destruct R as (R1 & R2). unfold lin3exf_root.XR in R1,R2.
 assert (By:lin3e699_pin.measured k (Z.to_nat Q)=Yq k 20 5*lam2^(Q+2)) by (unfold lin3e699_pin.measured;rewrite Nat2Z.inj_add,Z2Nat.id by lia;reflexivity).
 rewrite By in W1,W2. pose proof (lin3w13_rootg.yq_pos k K) as Y.
 assert (Lq:0<lam2^(Q+2)) by (apply Z.pow_pos_nonneg;[reflexivity|lia]). assert (Pp:0<paired^a) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
 assert (La:forall n,0<=n -> 0<lam2^n) by (intros n N;apply Z.pow_pos_nonneg;[reflexivity|exact N]).
 set (Yv:=Yq k 20 5) in *. set (A:=2^pK k) in *. set (L:=lam2^(Q+2)) in *. set (Pa:=paired^a) in *.
 assert (I1:Pa<lam2*L).
 { assert (S1:Pa*Yv*N1<=(lam2*N2*(160*F4))*(Yv*L)).
   { apply Z.le_trans with (lam2*N2*A);[lia|]. replace (lam2*N2*(160*F4)*(Yv*L)) with ((lam2*N2)*(160*F4*(Yv*L))) by ring.
     apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|lia]. }
   assert (S2:Pa*N1<=(lam2*N2*(160*F4))*L).
   { apply (Z.mul_le_mono_pos_r _ _ Yv Y). replace (Pa*N1*Yv) with (Pa*Yv*N1) by ring. replace (lam2*N2*(160*F4)*L*Yv) with (lam2*N2*(160*F4)*(Yv*L)) by ring. exact S1. }
   assert (S3:(lam2*N2*(160*F4))*L<(lam2*L)*N1).
   { replace ((lam2*L)*N1) with ((lam2*N1)*L) by ring. apply Z.mul_lt_mono_pos_r;[exact Lq|vm_compute;reflexivity]. }
   assert (S4:Pa*N1<(lam2*L)*N1) by lia. apply (Z.mul_lt_mono_pos_r N1);[vm_compute;reflexivity|exact S4]. }
 assert (I2:lam2^(2*a+a/23)<=Pa).
 { assert (E1:lam2^(2*a+a/23)=lam2^(a/23)*(lam2^2)^a) by (rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (try apply Z.div_pos;lia);f_equal;ring).
   assert (E2:lam2^(a/23)<=3^a).
   { apply Z.le_trans with ((3^23)^(a/23));[apply Z.pow_le_mono_l;split;[vm_compute;discriminate|vm_compute;discriminate]|].
     rewrite <-Z.pow_mul_r by (try apply Z.div_pos;lia). apply Z.pow_le_mono_r;[lia|]. pose proof (Z.mul_div_le a 23 ltac:(lia)). lia. }
   assert (E3:3^a*(lam2^2)^a<=Pa).
   { unfold Pa. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[vm_compute;discriminate|vm_compute;discriminate]. }
   rewrite E1. apply Z.le_trans with (3^a*(lam2^2)^a);[|exact E3]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;vm_compute;discriminate|exact E2]. }
 assert (Qlo:2*a+a/23<Q+3).
 { assert (H:lam2^(2*a+a/23)<lam2^(Q+3)) by (replace (Q+3) with (1+(Q+2)) by ring;rewrite (Z.pow_add_r lam2 1 (Q+2)),Z.pow_1_r by lia;fold L;lia).
   apply Z.pow_lt_mono_r_iff in H;[exact H|vm_compute;reflexivity|lia]. }
 assert (U1:5*N2*L<8*mu*N1*Pa).
 { assert (S1:5*N2*L*Yv<8*mu*N1*Pa*Yv).
   { apply Z.le_lt_trans with (8*N2*A);[replace (5*N2*L*Yv) with (N2*(5*(Yv*L))) by ring;replace (8*N2*A) with (N2*(8*A)) by ring;apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|lia]|].
     replace (8*mu*N1*Pa*Yv) with (8*(mu*(Pa*Yv)*N1)) by ring. lia. }
   apply (Z.mul_lt_mono_pos_r Yv);[exact Y|exact S1]. }
 assert (U2:Pa<=lam2^(2*a+(a/17+1))).
 { assert (E1:lam2^(2*a+(a/17+1))=lam2^(a/17+1)*(lam2^2)^a) by (rewrite <-Z.pow_mul_r,<-Z.pow_add_r by (try apply Z.div_pos;lia);f_equal;ring).
   assert (E2:4^a<=lam2^(a/17+1)).
   { apply Z.le_trans with ((2^35)^(a/17+1));[|apply Z.pow_le_mono_l;split;[vm_compute;discriminate|vm_compute;discriminate]].
     replace (4^a) with (2^(2*a)) by (rewrite Z.pow_mul_r by lia;reflexivity). rewrite <-Z.pow_mul_r by (try apply Z.div_pos;lia).
     apply Z.pow_le_mono_r;[lia|]. pose proof (Z.mul_div_le a 17 ltac:(lia)). pose proof (Z.mod_pos_bound a 17 ltac:(lia)). pose proof (Z.div_mod a 17 ltac:(lia)). lia. }
   assert (E3:Pa<=4^a*(lam2^2)^a).
   { unfold Pa. rewrite <-Z.pow_mul_l. apply Z.pow_le_mono_l. split;[vm_compute;discriminate|vm_compute;discriminate]. }
   rewrite E1. apply Z.le_trans with (4^a*(lam2^2)^a);[exact E3|]. apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;vm_compute;discriminate|exact E2]. }
 assert (Qhi:Q+2<2*a+(a/17+1)+4).
 { assert (H:L<lam2^(2*a+(a/17+1)+4)).
   { rewrite Z.pow_add_r by (try apply Z.div_pos;lia). set (M:=lam2^(2*a+(a/17+1))) in *.
     assert (S1:5*N2*L<8*mu*N1*M).
     { apply Z.lt_le_trans with (8*mu*N1*Pa);[exact U1|]. apply Z.mul_le_mono_nonneg_l;[vm_compute;discriminate|exact U2]. }
     assert (S2:8*mu*N1*M<=5*N2*(M*lam2^4)).
     { replace (5*N2*(M*lam2^4)) with ((5*N2*lam2^4)*M) by ring. apply Z.mul_le_mono_nonneg_r;[unfold M;apply Z.pow_nonneg;vm_compute;discriminate|vm_compute;discriminate]. }
     assert (S3:5*N2*L<5*N2*(M*lam2^4)) by lia. apply (Z.mul_lt_mono_pos_l (5*N2));[vm_compute;reflexivity|exact S3]. }
   apply Z.pow_lt_mono_r_iff in H;[exact H|vm_compute;reflexivity|pose proof (Z.div_pos a 17);lia]. }
 unfold C. clear - Qlo Qhi Ab. destruct ev;split;try split;lia.
Qed.
