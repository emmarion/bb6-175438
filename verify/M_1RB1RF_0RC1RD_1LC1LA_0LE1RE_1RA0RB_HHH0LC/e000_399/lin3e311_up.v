From L3 Require lin3e20_zone lin3e27_geo lin3e302_rise lin3e305_room lin3e305_transfer lin3e311_factor lin3e38_lvl lin3e39_inst lin3e40_w4.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e27_geo lin3e302_rise lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e20_zone lin3e305_room lin3e305_transfer lin3e311_factor.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
 - repeat first [apply Z.mul_nonneg_nonneg|apply Z.pow_nonneg|lia].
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
   + apply Z.mul_nonneg_nonneg;[pose proof (lamNext_ge l H);lia|].
     apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia.
   + apply Z.mul_le_mono_nonneg_r;[assumption|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;lia|exact I].
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;lia|exact (upward_floor P l n V a H N U A R)]].
   fold x. apply Z.eq_le_incl;ring.
Qed.
