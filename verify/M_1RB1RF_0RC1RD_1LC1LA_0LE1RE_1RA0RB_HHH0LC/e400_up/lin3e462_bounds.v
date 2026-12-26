From L3 Require lin3e223_place lin3e227_upper lin3e257_gate lin3e257_measured lin3e27_geo lin3e305_room lin3e318_ratio lin3e322_limits lin3e322_scale lin3e324_norm lin3e324_price lin3e38_k2 lin3e38_lvl lin3e38_sz.
From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_lvl lin3e223_place lin3e322_limits lin3e305_room lin3e318_ratio lin3e324_norm lin3e322_scale lin3e227_upper lin3e257_measured lin3e257_gate lin3e324_price.
From Coq Require Import List.
Import ListNotations.
From L3 Require Import lin3e38_sz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma band_bounds l k x t :
 10000<=l -> 1000<=x -> 0<=k -> k<=l*x -> 10*x<=t -> 3*t<=32*x ->
 1000*vL l k (t+8*x)<=20000*l*x /\
 24500*l*x<=1000*vL l k (25*x) /\ 25*x<t+16*x.
Proof. intros. unfold vL. repeat split;nia. Qed.
Lemma band_room P l k : RegSz P -> 10000<=l -> 0<=k ->
 let x:=4^Z.of_nat P in let t:=tollL P in
 k<=l*x ->
 1000*vL l k (t+8*x)<=20000*l*x /\
 24500*l*x<=1000*vL l k (25*x) /\ 25*x<t+16*x.
Proof.
 intros R L K x t H. apply band_bounds; try assumption.
 all: pose proof (proj1 R); pose proof (p4_large P ltac:(lia)); pose proof (L_A P R);
   unfold x,t,tollL;rewrite ?(UK_R P R);lia.
Qed.
Definition band_pay ka v r j :=
 let d:=lowD ka v in let x:=sizeR ka in
 8*x<=outR d r j-tollL (upperP ka)<16*x.
Local Opaque lin3e259_block.currentR lin3e9_unit.AP tollL outR lin3e316_cross.fits_before kap2K.
Lemma band_price ka v r j :
 (3<=ka)%nat -> kap2K ka<=lam2*sizeR ka ->
 capR j 20000*sizeR ka<=costR j*vL lam2 (kap2K ka) r ->
 costR j*vL lam2 (kap2K ka) r<=capR j 24500*sizeR ka ->
 band_pay ka v r j.
Proof.
 intros K M J U. unfold costR,capR in J,U.
 assert (L:10000<=lam2) by (clear;unfold lam2;lia).
 assert (B:2<=lam2) by lia.
 destruct (band_room (upperP ka) lam2 (kap2K ka) (regPL ka 1 K) L
    (kap_all ka 0 K) M) as (T & V & Z0).
 pose proof (over_bound (lowD ka v) r j _ B
    (cap_down _ _ _ _ _ _ _ B T J)) as Lo.
   pose proof (under (lowD ka v) r j _ B
    (cap_up _ _ _ _ _ _ _ B V U)) as Hi.
   fold (sizeR ka) in Lo,Hi,Z0. unfold band_pay. lia.
Qed.
