(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e237_to_xx0_contact e38_to_e239_charge e39_to_e311_floor e39_to_w48_pow.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e305_poly.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e302_positive.
Lemma broad_slope l A F :
 2<=l -> 128<=A -> 1<=F ->
 slope l A F <= 4*F*lamNext l*(A*(l*muL l^3)).
Proof.
 intros L U V. pose proof (large_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;(first [clear - H L M U m; nia | clear - M m; nia | nia])).
 assert (D:N*(4*m-A*m^2)<=0) by (apply Z.mul_nonneg_nonpos;nia).
 assert (B:b+c<=2*(A*b)) by nia.
 assert (G:0<=A*b-c) by nia.
 assert (E:(N-1)*2*F*(A*b-c)<=2*F*N*(A*b)) by (apply Z.mul_le_mono_nonneg;(first [clear - V T G L U;nia | clear - M N T V m; nia | clear - B Hb Hc L M N U V b c m; nia | clear - G b c; nia | clear - Hc b c; nia | nia])).
 assert (W:2*(A*b)<=2*F*N*(A*b)).
 { apply Z.mul_le_mono_nonneg_r;(first [clear - L U H V T;nia | clear - B G Hb Hc L M U b c m; nia | clear - B H Hb Hc L M N T U V b c m; nia | nia]). }
 lia.
Qed.
Lemma spread_size l : 2<=l -> 0<=spread l<=32*l^3.
Proof.
 intro L. unfold spread,muL. split.
 - apply Z.mul_nonneg_nonneg;nia.
 - replace (32*l^3) with (4*l*8*l^2) by ring.
   eapply Z.le_trans with (5*l*(5*l^2)).
   + apply Z.mul_le_mono_nonneg;nia.
   + assert (0<=l^3) by (apply Z.pow_nonneg;lia). nia.
Qed.
Local Opaque slope spread.
Lemma multiplier_bound l x :
 2<=l -> 1<=x ->
 multiplier l (128*x) (1024*x^2) <= 2^30*x^3*l^3*lamNext l^2.
Proof.
 intros L X. unfold multiplier.
 pose proof (broad_slope l (128*x) (1024*x^2) L ltac:(lia) ltac:(nia)) as B.
 pose proof (spread_size l L) as [C U].
 pose proof (lamNext_ge l L) as K.
 assert (A:0<4*(1024*x^2)*lamNext l*(128*x*(l*muL l^3))).
 { repeat match goal with |- 0<_*_=>apply Z.mul_pos_pos | |- 0<_^_=>apply Z.pow_pos_nonneg end;unfold muL;lia. }
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact C|exact B]|].
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[apply Z.lt_le_incl;exact A|exact U]|].
 replace (32*l^3*(4*(1024*x^2)*lamNext l*(128*x*(l*muL l^3)))) with
   (2^24*x^3*l^3*lamNext l*(l*muL l^3)) by ring.
 replace (2^30*x^3*l^3*lamNext l^2) with
   (2^24*x^3*l^3*lamNext l*(64*lamNext l)) by ring.
 apply Z.mul_le_mono_nonneg_l.
 - repeat match goal with |- 0<=_*_=>apply Z.mul_nonneg_nonneg | |- 0<=_^_=>apply Z.pow_nonneg end;lia.
 - unfold lamNext. set (m:=muL l).
   replace (64*(l*m)^2) with (l*m^2*(64*l)) by ring.
   replace (l*m^3) with (l*m^2*m) by ring.
   apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;nia|unfold m,muL;lia].
Qed.
Local Opaque multiplier lamNext.
Lemma factor_bound P l : 2<=l ->
 factor P l <= 2^30*(4^Z.of_nat P)^3*l^3*lamNext l^2.
Proof.
 intro L. unfold factor.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 - apply multiplier_bound;[exact L|apply (Z.pow_le_mono_r 4 0);lia].
 - rewrite <-Z.pow_mul_r by lia. change 1024 with (4^5).
   rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
End lin3e305_poly.

Module lin3e305_weight.
Import lin3e27_geo lin3e302_pure lin3e302_positive lin3e302_rise lin3e305_poly.
Lemma mu_growth l n : 2<=l ->
 muL l^Z.of_nat n<=2^(2*Z.of_nat n)*l^Z.of_nat n.
Proof.
 intro L. rewrite Z.pow_mul_r,<-Z.pow_mul_l by lia.
 apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma prev_marker l n : 2<=l -> (0<n)%nat ->
 muL l^Z.of_nat (n-1)*l<=2^(2*Z.of_nat n)*l^Z.of_nat n.
Proof.
 intros L K. eapply Z.le_trans;[|apply mu_growth;assumption].
 replace (muL l^Z.of_nat n) with (muL l^Z.of_nat (n-1)*muL l).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg|];unfold muL;lia.
 - replace (Z.of_nat n) with (Z.succ (Z.of_nat (n-1))) by lia.
   rewrite Z.pow_succ_r by lia. ring.
Qed.
Local Opaque factor lamNext.
Lemma weight_bound P l n V :
 2<=l -> (0<n)%nat -> 0<=V ->
 let x:=4^Z.of_nat P in let L:=lamNext l in
 upward P l n V*l<=2^30*x^3*l^3*L*2^(2*Z.of_nat n)*V.
Proof.
 intros H N U x L. pose proof (lamNext_ge l H) as A. fold L in A.
 assert (Q:0<L*l^Z.of_nat n) by (apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ _ Q)).
 rewrite Z.mul_assoc.
 assert (F:L*l^Z.of_nat n*upward P l n V<=factor P l*muL l^Z.of_nat (n-1)*V).
 { unfold upward. apply Z.mul_div_le;exact Q. }
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[lia|exact F]|].
 replace (factor P l*muL l^Z.of_nat (n-1)*V*l) with
   (factor P l*(muL l^Z.of_nat (n-1)*l)*V) by ring.
 replace (L*l^Z.of_nat n*(2^30*x^3*l^3*L*2^(2*Z.of_nat n)*V)) with
   (2^30*x^3*l^3*L^2*(2^(2*Z.of_nat n)*l^Z.of_nat n)*V) by ring.
 apply Z.mul_le_mono_nonneg_r;[assumption|]. apply Z.mul_le_mono_nonneg.
 - pose proof (factor_pos P l H);lia.
 - exact (factor_bound P l H).
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;unfold muL|];lia.
 - exact (prev_marker l n H N).
Qed.
End lin3e305_weight.

Module lin3e305_transfer.
Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e20_zone lin3e305_room lin3e305_rate lin3e305_weight.
Lemma quartic_size P :
 4^Z.of_nat (Pnx P)=2^16*(4^Z.of_nat P)^4.
Proof.
 change (2^16) with (4^8). rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia.
 f_equal. unfold Pnx. lia.
Qed.
Lemma scale_pos ka i : 0<row_scale ka i.
Proof. unfold row_scale. apply Z.mul_pos_pos;[pose proof (lamT_ge i);lia|apply Z.pow_pos_nonneg;lia]. Qed.
Local Opaque upward lamNext depth_unit.
Theorem transfer_size ka i n V :
 (0<n)%nat -> 0<=V ->
 upward (PL ka (S i)) (lamT i) n V * row_scale ka i <=
   2^(129*depth_unit i+2*Z.of_nat n)*V * row_scale ka (S i).
Proof.
 intros H B. set (P:=PL ka (S i)). set (l:=lamT i).
 change (upward P l n V*(l*4^Z.of_nat P)<=
   2^(129*depth_unit i+2*Z.of_nat n)*V * (lamNext l*4^Z.of_nat (Pnx P))).
 pose proof (lamT_ge i) as D. fold l in D.
 pose proof (depth_pos i) as I.
 rewrite quartic_size,Z.pow_add_r by lia.
 set (x:=4^Z.of_nat P).
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 rewrite Z.mul_assoc.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[exact X|exact (weight_bound P l n V D H B)]|].
 eapply Z.le_trans with ((2^14*l^3*2^(2*Z.of_nat n))*V*(lamNext l*(2^16*x^4))).
 - apply Z.eq_le_incl. fold x. ring.
 - apply Z.mul_le_mono_nonneg_r.
   + apply Z.mul_nonneg_nonneg;[pose proof (lamNext_ge _ D);lia|].
     apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
   + apply Z.mul_le_mono_nonneg_r;[exact B|]. apply Z.mul_le_mono_nonneg_r;
       [apply Z.pow_nonneg;lia|exact (transfer_rate i)].
Qed.
Local Opaque row_scale.
Lemma transfer_step ka i n V E F :
 (0<n)%nat -> 0<=V -> 0<=F -> F+129*depth_unit i+2*Z.of_nat n<=E ->
 2^E*V<=row_scale ka i ->
 2^F*upward (PL ka (S i)) (lamT i) n V<=row_scale ka (S i).
Proof.
 intros N B Z L W. pose proof (depth_pos i) as D.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos ka i))).
 rewrite <-Z.mul_assoc.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact (transfer_size ka i n V N B)]|].
 rewrite !Z.mul_assoc,<-Z.pow_add_r by lia.
 rewrite (Z.mul_comm (row_scale ka (S i))).
 apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos ka (S i));lia|].
 eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact B|apply Z.pow_le_mono_r;lia].
Qed.
End lin3e305_transfer.

Module lin3e311_kappa.
Import lin3e27_geo lin3e302_slope lin3e38_lvl lin3e39_inst lin3e39_sz lin3e42_fast lin3e40_w4 lin3e20_zone lin3e304_many lin3e305_room lin3e305_poly
 lin3e305_transfer.
Lemma row_constant l x p k :
 2<=l -> 1<=x -> 0<=p -> 0<=k<=l*x ->
 spread l*((l-1)*(64*x-18*p-17)+10*k)<=lamNext l*(2^16*x^4).
Proof.
 intros L X P K. pose proof (spread_size l L) as [U V].
 assert (D: (l-1)*(64*x-18*p-17)+10*k<=74*l*x) by nia.
 eapply Z.le_trans with (32*l^3*(74*l*x)).
 - eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact U|exact D]|].
   apply Z.mul_le_mono_nonneg_r;[nia|exact V].
 - replace (32*l^3*(74*l*x)) with (l^4*(2368*x)) by ring.
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;lia.
   + unfold lamNext. replace (l^4) with ((l*l)^2) by ring.
     apply Z.pow_le_mono_l;unfold muL;nia.
   + lia.
   + assert (B:x^1<=x^4) by (apply Z.pow_le_mono_r;lia).
     rewrite Z.pow_1_r in B. lia.
Qed.
Local Opaque kapLv.
Theorem next_constant ka i : (3<=ka)%nat -> kapT ka i<=row_scale ka i ->
 kapT ka (S i)<=row_scale ka (S i).
Proof.
 intros K H. unfold row_scale in *.
 change (kapLv (lamT i) (kapT ka i) (PL ka (S i)) <=
   lamNext (lamT i)*4^Z.of_nat (Pnx (PL ka (S i)))).
 rewrite quartic_size.
 pose proof (kapLv_form (lamT i) (kapT ka i) (PL ka (S i)) 0) as B.
 rewrite Z.mul_0_r, Z.add_0_r in B. rewrite B.
 pose proof (lin3e237_budget.row_const _ (regA_PL ka (S i) K)) as T.
 replace (0-4-CONL (PL ka (S i))) with
    (64*4^Z.of_nat (PL ka (S i))-18*Z.of_nat (PL ka (S i))-17) by lia.
 apply row_constant;[apply lamT_ge|apply (Z.pow_le_mono_r 4 0);lia|lia|].
 exact (conj (kap_all _ _ K) H).
Qed.
Theorem threshold_bound ka i : kapT ka i<=row_scale ka i ->
 threshold ka i<=2*row_scale ka i.
Proof.
 unfold row_scale,threshold,vL.
 set (l:=lamT i).
 pose proof (lamT_ge i) as H. fold l in H.
 intro B. nia.
Qed.
End lin3e311_kappa.

Module lin3e311_small.
Import lin3e27_geo lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e305_weight lin3e302_test.
Local Opaque lamT row_scale threshold.
Theorem price_small ka i n a V E b :
 (3<=ka)%nat -> 0<=V -> 0<=b -> lamT i <= 2^b ->
 4+2*Z.of_nat n+b*Z.of_nat a<=E ->
 2^E*V<=row_scale ka i ->
 fits_weight (lamT i) (threshold ka i) V n a.
Proof.
 intros K H B D U W. pose proof (threshold_room ka i K) as T.
 pose proof (lamT_ge i) as L. set (l:=lamT i) in *.
 set (p:=2*Z.of_nat n) in *. set (q:=b*Z.of_nat a) in *.
 assert (Y:2^p*2^q*V<threshold ka i).
 { assert (G:2^4*(2^p*2^q*V)<=row_scale ka i).
   { rewrite !Z.mul_assoc,<-!Z.pow_add_r by lia.
     eapply Z.le_trans;[|exact W]. apply Z.mul_le_mono_nonneg_r;[exact H|apply Z.pow_le_mono_r;lia]. }
   change (2^4) with 16 in G. lia. }
 unfold fits_weight. rewrite Z.mul_assoc.
 eapply Z.le_lt_trans with ((2^p*l^Z.of_nat n)*2^q*V).
 - apply Z.mul_le_mono_nonneg_r;[exact H|].
   apply Z.mul_le_mono_nonneg.
   + apply Z.pow_nonneg;unfold muL;lia.
   + exact (mu_growth l n L).
   + apply Z.pow_nonneg;lia.
   + unfold q. rewrite Z.pow_mul_r by lia. apply Z.pow_le_mono_l;lia.
 - replace (2^p*l^Z.of_nat n*2^q*V) with (l^Z.of_nat n*(2^p*2^q*V)) by ring.
   apply Z.mul_lt_mono_pos_l;[apply Z.pow_pos_nonneg;lia|exact Y].
Qed.
End lin3e311_small.
