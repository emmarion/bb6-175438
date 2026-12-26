From L3 Require lin3e105_skel lin3e11_inv lin3e20_zone lin3e223_place lin3e257_measured lin3e27_geo lin3e35_kap lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e504_hist lin3e530_ledger lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e665_align lin3e669_origin lin3e712_rest lin3e714_digit lin3e714_train lin3e93_sweep lin3e9_unit.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e223_place lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass lin3e309_factors.base_power lin3e309_factors.root_power lin3e546_gate.rootLimit lin3e83_law.pK P0K.
From L3 Require Import lin3e9_unit lin3e659_bound lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt.
From L3 Require Import lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e309_factors.root_power.
From L3 Require Import lin3e665_align lin3e105_skel lin3e20_zone lin3e714_digit lin3e714_train lin3e664_prefix lin3e11_inv lin3e594_prefix lin3e530_ledger lin3e712_rest lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt wideMarker.
Definition taggedGap P g := ranged P g /\ rN g=3.
Lemma marker_digit k q j :
 7<=k -> j<q ->
 (valueAt (lowD k 3) (due k 0) q j mod 4=3)%Z.
Proof.
 intros K H. destruct q as [|q];[lia|].
 pose proof (payment_digit k ltac:(lia)) as B.
 rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
 change ((lam2*valueAt (lowD k 3) (due k 0) q j+kap2K k) mod 4=3)%Z.
 unfold lam2. lia.
Qed.
Lemma tagged_price P x :
 RegSz P -> P mod 4=0 -> (0<=x<=AP P)%Z -> (x mod 4=3)%Z ->
 taggedGap P (Z.to_N (KR P+4-3*x)).
Proof.
 intros R M X D. rewrite (AP_R _ R) in X. rewrite (KR_R _ R).
 pose proof (L_A _ R) as A. pose proof (lin3e38_sz.A_big _ R).
 split.
 - unfold ranged. rewrite p4_eq. lia.
 - apply Nat.mod_divide in M;[|lia]. destruct M as [w M]. apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod. change (Z.of_N 4) with 4%Z. lia.
Qed.
Theorem saved_gaps k q :
 let d:=lowD k 3 in let r:=due k 0 in
 7<=k -> length (previousGaps k q)=wideMarker d r q /\
 Forall (taggedGap (upperP k)) (previousGaps k q).
Proof.
 intros d r K.
 destruct (usable d r q (proj1 (bottom_ready k K))) as (J & _ & H).
 unfold previousGaps,passGaps,gapsOf,saved,ledger,tagged. fold d r.
 replace (S q-1) with q by lia.
 split;[rewrite !length_map,length_seq;reflexivity|].
 rewrite !Forall_map. apply Forall_forall. intros i I. apply in_seq in I.
 assert (L:i<wideMarker d r q) by lia.
 pose proof (Nat.Div0.mul_div_le q 2).
 specialize (H i L).
 change (taggedGap (upperP k) (Z.to_N (KR (upperP k)+4-3*valueAt d r q i))).
 apply tagged_price.
 - exact (regPL k 1 ltac:(lia)).
 - apply Nat.mod_divide;[lia|]. exists (PK k+2). unfold upperP,Pnx. lia.
 - change (lo2K k<=valueAt d r q i<=AP (upperP k))%Z in H. unfold lo2K in H. lia.
 - exact (marker_digit k q i K ltac:(lia)).
Qed.
