From L3 Require lin3e223_place lin3e227_upper lin3e257_gate lin3e257_measured lin3e259_block lin3e27_geo lin3e305_room lin3e309_factors lin3e316_cross lin3e318_ratio lin3e321_compare lin3e322_scale lin3e324_cost lin3e324_norm lin3e324_price lin3e336_bounds lin3e38_k2 lin3e38_lvl.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e309_factors lin3e38_k2 lin3e223_place lin3e321_compare lin3e305_room lin3e318_ratio lin3e324_norm lin3e322_scale lin3e259_block lin3e227_upper lin3e257_measured lin3e257_gate lin3e316_cross lin3e324_price lin3e324_cost.
From Coq Require Import List.
Import ListNotations.
From L3 Require Import lin3e336_bounds lin3e38_lvl.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition row_bounds ka v A q j :=
 let d:=lowD ka v in let r:=currentR ka A q in let x:=sizeR ka in
 fits_before d r j (5*x) /\
 4*x<=outR d r j-tollL (upperP ka)<8*x.
Local Opaque currentR lin3e9_unit.AP tollL outR fits_before kap2K.
Lemma row_test ka v A q j :
 (3<=ka)%nat -> 2*kap2K ka<=lam2*sizeR ka ->
 costR (Nat.pred j)*root_value ka A q<=capR (Nat.pred j) 4000*sizeR ka ->
 capR j 15200*sizeR ka<=costR j*root_value ka A q ->
 costR j*root_value ka A q<=capR j 16000*sizeR ka ->
 row_bounds ka v A q j.
Proof.
 intros K M H J U. unfold root_value,costR,capR in H,J,U.
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by lia.
 destruct (price_room (upperP ka) lam2 (kap2K ka) (regPL ka 1 K) L
    (kap_all ka 0 K) M) as (W & T & V & Z0).
 split.
 - exact (cap_up _ _ _ _ _ _ _ B W H).
 - pose proof (over_bound (lowD ka v) (currentR ka A q) j _ B
    (cap_down _ _ _ _ _ _ _ B T J)) as Lo.
   pose proof (under (lowD ka v) (currentR ka A q) j _ B
    (cap_up _ _ _ _ _ _ _ B V U)) as Hi.
   fold (sizeR ka) in Lo,Hi,Z0. lia.
Qed.
Theorem row_prices i : (i<6)%nat -> row_bounds 5 3 8 (196+i) (lineR i).
Proof.
 intro I. pose proof (proj1 (forallb_forall _ _) six_tight i
   (proj2 (in_seq 6 0 i) ltac:(lia))) as E.
 unfold tight in E. repeat rewrite Bool.andb_true_iff in E.
 destruct E as [[U D] V]. apply Z.leb_le in U,D,V.
 assert (S:0<rs) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (X:0<=sizeR 5) by (unfold sizeR; apply Z.pow_nonneg;clear;lia).
 assert (F:0<=lam2^Z.of_nat i) by (clear;apply Z.pow_nonneg;unfold lam2;lia).
 assert (G:forall j,0<=costR j) by (clear;intro;unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia]).
 apply row_test; [clear;lia|exact half5| | |].
 - exact (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj2 root196) (ratioR i) U).
 - exact (compare_down _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj1 root196) (ratioR i) D).
 - exact (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj2 root196) (ratioR i) V).
Qed.
