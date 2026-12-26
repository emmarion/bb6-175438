From L3 Require lin3e105_skel lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e38_win lin3e504_hist lin3e573_order lin3e665_align lin3e669_origin lin3e702_case lin3e712_view lin3e713_cash lin3e93_sweep.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e227_upper lin3e257_measured lin3e504_hist lin3e573_order lin3e669_origin lin3e93_sweep.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e547_product.increase lin3e547_product.startMass lin3e547_product.limitMass lin3e309_factors.base_power lin3e309_factors.root_power lin3e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
From L3 Require Import lin3e702_case lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Opaque valueAt.
From L3 Require Import lin3e712_view lin3e93_sweep.
Local Open Scope Z_scope.
Local Transparent lin3e309_factors.root_power.
From L3 Require Import lin3e665_align lin3e38_win lin3e713_cash lin3e105_skel lin3e20_zone lin3e93_sweep.
Local Open Scope Z_scope.
Lemma payment_digit k : (3<=k)%nat -> kap2K k mod 4=3.
Proof.
 intro K.
 pose proof (hres2_K k K) as E. pose proof (c2K_m4 k K) as C.
 apply Z.mod_divide in E;[|change (4^Z.of_nat (S (k+5))<>0);apply Z.pow_nonzero;lia].
 destruct E as [u U].
 change (kap2K k+(lam2-1)*c2K k=u*4^Z.of_nat (S (k+5))) in U.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in U by lia.
 replace (u*(4*4^Z.of_nat (k+5))) with (4*(u*4^Z.of_nat (k+5))) in U by ring.
 unfold lam2 in U. lia.
Qed.
Lemma first_cash_digit k q :
 (7<=k)%nat -> valueAt (lowD k 3) (due k 0%nat) (S q) 0 mod 4=3.
Proof.
 intro K. pose proof (payment_digit k ltac:(lia)) as A.
 rewrite aged_mark by (exact (proj1 (proj1 (bottom_ready k K)))||lia).
 change ((lam2*valueAt (lowD k 3) (due k 0%nat) q 0+kap2K k) mod 4=3).
 unfold lam2. lia.
Qed.
Theorem end_digit k q :
 (7<=k)%nat -> lowerBand k q -> rN (paidGap k q)=3%nat.
Proof.
 intros K H. pose proof (first_cash_digit k q K) as A.
 pose proof (proj1 (end_price k q K H)) as P.
 assert (D:0<p4 (upperP k)) by (rewrite p4_eq;apply Z.pow_pos_nonneg;lia).
 apply Nat2Z.inj. unfold rN. rewrite N_nat_Z,N2Z.inj_mod.
 assert (M:tollL (upperP k) mod 4=0).
 { unfold tollL. rewrite (UK_R (upperP k) (regPL k 1 ltac:(lia))).
   unfold upperP,Pnx. lia. }
 unfold paidGap in *. cbv zeta in P |- *. change (Z.of_N 4) with 4. lia.
Qed.
