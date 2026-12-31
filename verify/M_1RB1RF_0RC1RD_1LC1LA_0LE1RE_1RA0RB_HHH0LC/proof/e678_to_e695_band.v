(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import landing e108_to_xv8_fall e35_to_e702_origin e9_to_e16_pi.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e678_scale.
Import lin3e35_hcr lin3e678_range.
(* The largest K with startBand K <= D. *)
Definition dropScale D := Z.to_nat ((Z.log2 (3*D-16)-3)/2).
Lemma band_power K D : (startBand K<=D <-> 2^(2*Z.of_nat K+3)<=3*D-16)%Z.
Proof.
 unfold startBand. replace (2*Z.of_nat K+3)%Z with (2*Z.of_nat (S K)+1)%Z by lia.
 rewrite Z.pow_add_r,Z.pow_mul_r by lia. change (2^2)%Z with 4%Z.
 rewrite pow4_L. change (2^1)%Z with 2%Z. lia.
Qed.
Lemma scale_at D K : (startBand K<=D<startBand (S K))%Z -> dropScale D=K.
Proof.
 intros [L U]. apply band_power in L. pose proof (proj2 (band_power (S K) D)) as V. unfold dropScale. set (g:=(3*D-16)%Z) in *.
 assert (B:(g<2^(2*Z.of_nat (S K)+3))%Z) by lia.
 assert (G:(0<g)%Z) by (pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat K+3) ltac:(lia) ltac:(lia));lia).
 apply Z.log2_le_pow2 in L;[|exact G]. apply Z.log2_lt_pow2 in B;[|exact G]. lia.
Qed.
End lin3e678_scale.

Module lin3e695_band.
Import lin3b1_jump lin3e9_unit lin3e9_inv lin3e35_kap lin3e35_cst lin3e35_hcr lin3e108_end lin3e678_range lin3e678_band lin3e678_scale.
Local Opaque UKg AP LpN.
Lemma pick_interval D h P : h<=P -> (startBand h<=D<startBand P)%Z ->
 let j:=dropScale D in h<=j<P /\ (startBand j<=D<startBand (S j))%Z.
Proof.
 intros L. induction L as [|P L IH];intros [H B] j;[lia|].
 destruct (Z_lt_ge_dec D (startBand P)) as [A|A].
 - destruct (IH (conj H A)) as [I J]. split;[unfold j;lia|exact J].
 - pose proof (conj (Z.ge_le _ _ A) B) as U. unfold j. rewrite (scale_at D P U). split;[lia|exact U].
Qed.
(* A price x past size P that misses the toll by D leaves D - 2 LpN n - 4 - r at a size n, r = x mod 4.  In a class whose least rest T is small, a rest
   below T is far below 0; so D does not fall between two sizes, and the climber lands at the largest size K with startBand K <= D. *)
Lemma rest_gap P h c x : window P h c -> (x mod mZ h=c)%Z -> exists T,(3*Z.of_nat P+1<=T /\ 7*T<=2*mZ h)%Z /\
 forall n,h<=n<=P -> let V:=(UKg P-x-2*Z.of_N (LpN n)-4-x mod 4)%Z in (V<T)%Z -> (V<=T-mZ h)%Z.
Proof.
 intros (T & [H2 HP] & (_ & [T3 _] & _) & T16 & [e E]) C. exists T. split;[exact (conj T3 T16)|]. intros n N V Neg.
 destruct (window_rest P h c x C) as [q Q]. destruct (LpN_diff n (P-n)) as [a L]. replace (n+(P-n)) with P in L by (lia).
 destruct (lin3e35_wok.pow_divide 4 (Z.of_nat (S h)) (Z.of_nat (S n)) ltac:(lia)) as [b F]. fold (mZ h) in F. rewrite F in L.
 pose proof (AP_UKg P ltac:(lia)) as U. pose proof (mZ_pos h) as M.
 assert (R:V=(T+(e+q+2*a*b)*mZ h)%Z) by (unfold V;clear - E Q L U;lia).
 rewrite R in Neg |- *. generalize (e+q+2*a*b)%Z Neg. clear - M. intros k Neg.
 destruct (Z_lt_le_dec k 0) as [G|G];[pose proof (Z.mul_le_mono_nonneg_r k (-1) (mZ h) ltac:(lia) ltac:(lia))|pose proof (Z.mul_nonneg_nonneg k (mZ h) G ltac:(lia))];lia.
Qed.
Theorem band_lands P h c x : let D:=(UKg P-x)%Z in let K:=dropScale D in
 16<=P -> window P h c -> (x mod mZ h=c)%Z -> (AP P<x<UKg P)%Z -> h<=K<P /\ Lands K (UKg K-D).
Proof.
 intros D K P16 W C B. pose proof W as (_ & [H2 HP] & _). destruct (rest_gap P h c x W C) as (T & TB & Low). fold D in Low.
 pose proof (Z.mod_pos_bound x 4 ltac:(lia)) as X4. set (r:=(x mod 4)%Z) in *. pose proof (AP_UKg P ltac:(lia)) as U.
 assert (E:(0<D<startBand P)%Z) by (unfold D,startBand;clear - B U;lia).
 assert (S0:(startBand h<=D)%Z).
 { pose proof (Low h ltac:(lia)) as N. pose proof (pow4_L h) as F. fold (mZ h) in F. unfold startBand. cbv zeta in N. clear - N F E X4 TB P16. lia. }
 destruct (pick_interval D h P HP (conj S0 (proj2 E))) as [J [V Up]]. fold K in J,V,Up. split;[exact J|].
 pose proof (separate_exact K ltac:(clear - H2 J;lia)) as Se. rewrite kap_kapG in Se. pose proof (kapG_le 3 K) as Kp.
 assert (En:(D<=endBand K)%Z).
 { pose proof (Low (S K) ltac:(clear - J;lia)) as N. unfold startBand in Up,Se. cbv zeta in N. clear - N Up Se Kp X4 TB P16 J. lia. }
 pose proof (proj2 (band_range K D ltac:(clear - H2 J;lia)) (conj V En)) as R.
 replace (UKg K-D)%Z with (x-UKg P+UKg K)%Z in * by (unfold D;ring).
 apply (window_lands P K h c x W);[clear - H2 J;lia|exact (proj1 J)|exact C|clear - R;lia].
Qed.
End lin3e695_band.
