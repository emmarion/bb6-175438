(* 8 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e17_to_f74_low e184_to_e227_upper e227_to_e335_child e229_to_e302_slope e252_to_e391_range e290_to_e549_weight
 e304_to_e309_five e305_to_e311_small e308_clock_to_five e309_factors_to_numbers e30_to_e40_chk e321_quad_to_quad e38_to_e579_speed e39_to_e365_tight
 e39_to_w08_pow.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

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

Module lin3e311_floor.
Import lin3e27_geo lin3e302_slope.
Lemma wide_difference l A :
 2<=l -> 128<=A ->
 let m:=muL l in
 A*lamNext l + A*m^2 <= A*(l*m^3)-(A+1+4*l)*m^2.
Proof.
 intros L U m. unfold lamNext. fold m.
 assert (M:2*l<=m) by (unfold m,muL;lia).
 assert (D:l^2+1<=l*m-1-l) by nia.
 assert (E:A*l^2+A<=A*(l*m)-(A+1+4*l)).
 { pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) D). nia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ (m^2) ltac:(nia) E). nia.
Qed.
Lemma slope_floor l A F : 2<=l -> 128<=A -> 1<=F ->
 F*A*lamNext l^2<=slope l A F.
Proof.
 intros L U V. pose proof (wide_difference _ _ L U) as H.
 pose proof (lamNext_ge l L) as T.
 unfold slope. cbv zeta in H |- *. set (m:=muL l) in *. set (b:=l*m^3) in *.
 set (c:=(A+1+4*l)*m^2) in *. set (N:=lamNext l) in *.
 assert (M:5<=m) by (unfold m,muL;lia).
 assert (Hb:0<b) by (unfold b;apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 assert (Hc:0<c) by (unfold c;apply Z.mul_pos_pos;nia).
 clearbody b c m N.
 assert (E:N*F<=(N-1)*2*F) by nia.
 assert (X:0<=A*m^2) by (apply Z.mul_nonneg_nonneg;nia).
 assert (B:N*F*(A*N+A*m^2)<=(N-1)*2*F*(A*b-c)).
 { apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact E|nia|exact H]. }
 assert (G:N*(A*m^2)<=N*F*(A*m^2)) by (apply Z.mul_le_mono_nonneg_r;[exact X|clear - T V;nia]).
 clear - B G Hb Hc M T U V X;nia.
Qed.
End lin3e311_floor.

Module lin3e311_factor.
Import lin3e27_geo lin3e302_slope lin3e302_pure lin3e311_floor.
Lemma spread_floor l : 2<=l -> 8*l^3<=spread l.
Proof.
 intro L. unfold spread.
 replace (8*l^3) with (4*l*(l*(2*l))) by ring.
 apply Z.mul_le_mono_nonneg;unfold muL;nia.
Qed.
Local Opaque spread slope lamNext.
Theorem factor_floor P l : 2<=l ->
 2^20*(4^Z.of_nat P)^3*l^3*lamNext l^2<=factor P l.
Proof.
 intro L. unfold factor,multiplier.
 replace (4^Z.of_nat (2*P+5)) with (1024*(4^Z.of_nat P)^2).
 2:{ rewrite <- Z.pow_mul_r by lia. change 1024 with (4^5).
     rewrite <- Z.pow_add_r by lia. f_equal. lia. }
 set (x:=4^Z.of_nat P).
 assert (X:1<=x) by (apply (Z.pow_le_mono_r 4 0);lia).
 replace (2^20*x^3*l^3*lamNext l^2)
   with (8*l^3*(1024*x^2*(128*x)*lamNext l^2)) by ring.
 apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - exact (spread_floor l L).
 - apply Z.mul_nonneg_nonneg;nia.
 - apply slope_floor;nia.
Qed.
End lin3e311_factor.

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
 pose proof (cost_all _ (regA_PL ka (S i) K)) as T.
 replace (0-4-CONL (PL ka (S i))) with
    (64*4^Z.of_nat (PL ka (S i))-18*Z.of_nat (PL ka (S i))-17) by lia.
 apply row_constant;[apply lamT_ge|apply (Z.pow_le_mono_r 4 0);lia|lia|].
 exact (conj (kap_all _ _ K) H).
Qed.
Theorem threshold_bound ka i : kapT ka i<=row_scale ka i ->
 threshold ka i<=2*row_scale ka i.
Proof.
 unfold row_scale,threshold,vL.
 set (x:=4^_) in *. set (l:=lamT i).
 pose proof (lamT_ge i) as H. fold l in H.
 assert (X:1<=x) by (unfold x;apply (Z.pow_le_mono_r 4 0);lia).
 assert (G:(x-(12*Z.of_nat (PL ka (S i))+16))/4+1<=x) by lia.
 intro B. nia.
Qed.
End lin3e311_kappa.

Module lin3e311_up.
Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e20_zone lin3e305_room lin3e305_transfer lin3e311_factor.
Local Opaque lin3e302_pure.factor lamNext muL.
Lemma upward_floor P l n V a :
 2<=l -> (0<n)%nat -> 0<=V -> 0<=a ->
 2^a*l^Z.of_nat (n-1)<=muL l^Z.of_nat (n-1) ->
 let x:=4^Z.of_nat P in let L:=lamNext l in
 2^20*x^3*l^2*L*2^a*V<=upward P l n V.
Proof.
 intros H N U A R x L. pose proof (lamNext_ge l H) as G. fold L in G.
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 assert (Q:0<L*l^Z.of_nat n) by (apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;lia]).
 unfold upward. fold L. apply Z.div_le_lower_bound;[exact Q|].
 replace (Z.of_nat n) with (Z.succ (Z.of_nat (n-1))) by lia.
 rewrite Z.pow_succ_r by lia.
 replace (L*(l*l^Z.of_nat (n-1))*(2^20*x^3*l^2*L*2^a*V))
   with (2^20*x^3*l^3*L^2*(2^a*l^Z.of_nat (n-1))*V) by ring.
 apply Z.mul_le_mono_nonneg_r;[exact U|]. apply Z.mul_le_mono_nonneg.
 - repeat first [apply Z.mul_nonneg_nonneg|apply Z.pow_nonneg|(clear - G H L;lia)].
 - exact (factor_floor P l H).
 - apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
 - exact R.
Qed.
Theorem growth_floor ka i n V a b :
 (0<n)%nat -> 0<=V -> 0<=a -> 0<=b ->
 2^a*lamT i^Z.of_nat (n-1)<=muL (lamT i)^Z.of_nat (n-1) ->
 2^b<=lamT i^3 ->
 2^(4+a+b)*V*row_scale ka (S i) <=
 upward (PL ka (S i)) (lamT i) n V*row_scale ka i.
Proof.
 intros N U A B R I. set (P:=PL ka (S i)). set (l:=lamT i) in *.
 change (2^(4+a+b)*V*(lamNext l*4^Z.of_nat (Pnx P)) <=
         upward P l n V*(l*4^Z.of_nat P)).
 rewrite quartic_size,!Z.pow_add_r by lia.
 set (x:=4^Z.of_nat P).
 assert (X:0<=x) by (unfold x;apply Z.pow_nonneg;lia).
 pose proof (lamT_ge i) as H. fold l in H.
 eapply Z.le_trans with (2^4*2^a*l^3*V*(lamNext l*(2^16*x^4))).
 - apply Z.mul_le_mono_nonneg_r.
   + apply Z.mul_nonneg_nonneg;[pose proof (lamNext_ge l H);(clear - H0 l;lia)|].
     apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
   + apply Z.mul_le_mono_nonneg_r;[assumption|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;(clear;lia)|exact I].
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|exact (upward_floor P l n V a H N U A R)]].
   fold x. apply Z.eq_le_incl;ring.
Qed.
End lin3e311_up.

Module lin3e311_failure.
Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e304_many lin3e305_room lin3e305_transfer lin3e302_test lin3e311_up
 lin3e311_kappa.
Local Opaque row_scale threshold lamT muL.
Theorem upward_large ka i n V a b E F :
 (0<n)%nat -> 0<=V -> 0<=a -> 0<=b -> 0<=E -> 0<=F ->
 2^a*lamT i^Z.of_nat (n-1)<=muL (lamT i)^Z.of_nat (n-1) ->
 2^b<=lamT i^3 -> E<=F+(4+a+b) -> row_scale ka i<=2^E*V ->
 row_scale ka (S i)<=2^F*upward (PL ka (S i)) (lamT i) n V.
Proof.
 intros N U A B I J R T D H.
 pose proof (growth_floor ka i n V a b N U A B R T) as G.
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ (scale_pos ka i))).
 rewrite <- Z.mul_assoc. eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact G]].
 rewrite !Z.mul_assoc,<-Z.pow_add_r by (clear - A B J;lia).
 rewrite (Z.mul_comm (row_scale ka (S i))).
 apply Z.mul_le_mono_nonneg_r;[pose proof (scale_pos ka (S i));lia|].
 eapply Z.le_trans;[exact H|]. apply Z.mul_le_mono_nonneg_r;[assumption|apply Z.pow_le_mono_r;lia].
Qed.
Theorem price_large ka i n j V a b E :
 0<=V -> 0<=a -> 0<=b -> 0<=E ->
 2^a*lamT i^Z.of_nat n<=muL (lamT i)^Z.of_nat n ->
 2^b<=lamT i^Z.of_nat j -> 1+E<=a+b ->
 kapT ka i<=row_scale ka i -> row_scale ka i<=2^E*V ->
 ~fits_weight (lamT i) (threshold ka i) V n j.
Proof.
 intros U A B I R T D K H. pose proof (threshold_bound _ _ K) as C.
 assert (Y:threshold ka i<=2^a*2^b*V).
 { eapply Z.le_trans;[exact C|]. eapply Z.le_trans with (2*(2^E*V));[(clear - H;lia)|].
   rewrite Z.mul_assoc, <- Z.pow_add_r by lia. change 2 with (2^1) at 1.
   rewrite <- Z.pow_add_r by (clear - I;lia). apply Z.mul_le_mono_nonneg_r;[exact U|apply Z.pow_le_mono_r;lia]. }
 unfold fits_weight. apply Z.le_ngt. pose proof (lamT_ge i) as L.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|exact Y]|].
 rewrite Z.mul_assoc.
 replace (lamT i^Z.of_nat n*(2^a*2^b)*V)
    with (2^a*lamT i^Z.of_nat n*2^b*V) by ring.
 rewrite (Z.mul_assoc (_^_) (_^_) V).
 apply Z.mul_le_mono_nonneg_r;[exact U|]. apply Z.mul_le_mono_nonneg.
 - apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
 - exact R.
 - apply Z.pow_nonneg;lia.
 - exact T.
Qed.
End lin3e311_failure.

Module lin3e321_band.
Import lin3e27_geo lin3e302_pure lin3e309_factors lin3e38_sz lin3e38_lvl lin3e134_tok lin3e224_class lin3e224_guard lin3e223_place lin3e20_zone
 lin3e308_narrow lin3e308_clock lin3e309_orbit lin3e305_transfer lin3e321_poly lin3e321_rate lin3e35_kap lin3e321_quad.
Definition Rscale := 1000*Dscale*Kscale.
Definition transfer ka A Q :=
 factor (upperP ka) lam2*root_value ka A Q.
Definition unit_size ka := 4^Z.of_nat (PL ka 2).
Local Opaque Kscale magC gainC lam2 meter factor tok mag.
Lemma scaled_transfer ka A Q :
 (3<=ka)%nat -> lin3e224_class.largeExp ka (lin3e259_block.indexAt A Q) (lin3e259_block.waitingAt A Q) ->
 close (Kscale*meter ka A Q) (1631*base_power ka) ->
 995*Cscale*unit_size ka<=Rscale*transfer ka A Q<=1005*Cscale*unit_size ka.
Proof.
 intros K E Y.
 assert (B:1024<=base_power ka) by exact (proj1 (lin3e134_tok.A_big ka K)).
 assert (W:1024<=4^Z.of_nat (PK ka)) by (pose proof (lin3e38_sz.A_big _ (regP ka K));lia).
 assert (X:1024<=4^Z.of_nat (upperP ka)).
 { pose proof (lin3e38_sz.A_big _ (regPL ka 1 K)) as T.
   change (1000000<=4^Z.of_nat (upperP ka)) in T. lia. }
 unfold transfer. rewrite (value_factor _ _ _ K E),mag_form,<- (Z.mul_assoc 17 _ _),
   (Z.mul_comm (meter _ _ _)),(Z.mul_assoc 17 _ _),token_form by exact K.
 unfold unit_size. change (PL ka 2) with (Pnx (upperP ka)). rewrite quartic_size.
 exact (combined _ _ _ _ _ _ _ (base_four ka) (raised_power ka)
   (gain_near _ X) (mag_near _ W) (tok_near _ B) Y).
Qed.
Lemma five_band :
 995*Cscale*unit_size 5<=Rscale*transfer 5 8 192<=1005*Cscale*unit_size 5.
Proof. exact (scaled_transfer 5 8 192 ltac:(lia) (five_exp 192) meter192). Qed.
End lin3e321_band.

Module lin3e568_ratio.
Import lin3e39_inst lin3e302_pure lin3e38_lvl lin3e304_many lin3e311_factor lin3e311_kappa lin3e305_transfer lin3e305_room lin3e20_zone lin3e40_w4
 lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lam3 factor lamT kapT.
Lemma ceiling_ratio L H X T F :
 2<=L -> 2<=H -> 0<X -> L*X<16*T ->
 2^20*X^3*L^3*H^2<=F ->
 2*(H*(2^16*X^4))<=F*T.
Proof.
 intros A B C D E.
 assert (U:1<=L^3) by (pose proof (Z.pow_pos_nonneg L 3 ltac:(lia) ltac:(lia));lia).
 assert (V:2*H<=H^2) by nia.
 assert (G:2*H<=L^3*H^2) by (eapply Z.le_trans;[exact V|];nia).
 assert (W:X<=16*T) by nia.
 replace (2*(H*(2^16*X^4))) with (2^16*X^3*(2*H)*X) by ring.
 eapply Z.le_trans with (2^16*X^3*(L^3*H^2)*(16*T)).
 - apply Z.mul_le_mono_nonneg;[| |lia|exact W].
   + apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia].
   + apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact G].
 - replace (2^16*X^3*(L^3*H^2)*(16*T)) with (2^20*X^3*L^3*H^2*T) by ring.
   apply Z.mul_le_mono_nonneg_r;lia.
Qed.
Theorem ceiling_step k i :
 (6<=k)%nat -> kapT k i<=row_scale k i ->
 threshold k (S i)<=factor (PL k (S i)) (lamT i)*threshold k i.
Proof.
 intros K A. pose proof (threshold_room k i ltac:(lia)) as D.
 eapply Z.le_trans;[exact (threshold_bound k (S i) (next_constant k i ltac:(lia) A))|].
 unfold row_scale in D |- *.
 change (PL k (S (S i))) with (Pnx (PL k (S i))).
 rewrite quartic_size. apply (ceiling_ratio (lamT i));[apply lamT_ge|apply lamT_ge|apply Z.pow_pos_nonneg;lia|exact D|].
 rewrite lamT_S. apply factor_floor,lamT_ge.
Qed.
End lin3e568_ratio.
