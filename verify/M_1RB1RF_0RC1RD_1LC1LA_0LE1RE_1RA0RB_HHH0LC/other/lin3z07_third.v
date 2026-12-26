From L3 Require lin3e20_zone lin3e27_geo lin3e305_room lin3e305_transfer lin3e309_factors lin3e38_lvl lin3e39_inst lin3e514_deficit lin3e549_curve lin3e549_second lin3e550_gain lin3e566_law lin3e698_scale lin3f61_third.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e20_zone lin3e27_geo lin3e38_lvl lin3e39_inst lin3e305_room lin3e305_transfer lin3e309_factors lin3e549_second lin3e549_curve lin3e550_gain lin3e514_deficit lin3e566_law lin3e698_scale lin3f61_third.
Local Open Scope Z_scope.
Local Opaque lamNext.
Local Opaque lin3e302_slope.slope lin3e302_slope.spread.
Local Opaque lin3e302_pure.factor.
Local Opaque lam3 lin3e566_weight.childWeight basePrice.
Lemma pow4_ge1 n : 1<=4^Z.of_nat n.
Proof. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat n) ltac:(lia) ltac:(lia)). lia. Qed.
Lemma third_base_low k : (6<=k)%nat ->
 2^(2354+2*Z.of_nat k)*row_scale k 2<=thirdBase k*base_power k.
Proof.
 intro K. pose proof (proj1 (second_band k K)) as B.
 pose proof (base_positive k K) as V. pose proof (proj1 high_scale) as L.
 pose proof (child_low (upstairs k) lam3 (basePrice k) L (Z.lt_le_incl _ _ V)) as C.
 fold (thirdBase k) in C. pose proof third_bits as Bt.
 unfold row_scale in *. rewrite third_scale. change (lamT 1) with lam3 in B.
 change (PL k (S 2)) with (Pnx (upstairs k)). change (PL k (S 1)) with (upstairs k) in B.
 rewrite quartic_size. set (x:=4^Z.of_nat (upstairs k)) in *.
 assert (X:1<=x) by exact (pow4_ge1 _).
 set (N:=lamNext lam3) in *. assert (N2:2<=N) by exact (lamNext_ge _ L).
 set (W:=lam3^7*muL lam3^5) in *. set (bp:=base_power k) in *. set (bs:=basePrice k) in *.
 assert (Bp:0<=bp) by (unfold bp,base_power;apply Z.pow_nonneg;lia).
 set (e:=2^(568+2*Z.of_nat k)) in *.
 assert (E:2^(2354+2*Z.of_nat k)=e*(2*2^1785)).
 { unfold e. change 2 with (2^1) at 5. rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 rewrite E.
 assert (G0:0<=2^17*x^3*N).
 { repeat apply Z.mul_nonneg_nonneg;try lia;apply Z.pow_nonneg;lia. }
 assert (H1:2^17*x^3*(N*(lam3^6*muL lam3^5))*bs*bp<=thirdBase k*bp)
   by (apply Z.mul_le_mono_nonneg_r;[exact Bp|exact C]).
 assert (M5:0<=lam3^6*muL lam3^5).
 { apply Z.mul_nonneg_nonneg;apply Z.pow_nonneg;unfold muL;lia. }
 assert (H2:(2^17*x^3*N*(lam3^6*muL lam3^5))*(e*(lam3*x))<=(2^17*x^3*N*(lam3^6*muL lam3^5))*(bs*bp)).
 { apply Z.mul_le_mono_nonneg_l;[apply Z.mul_nonneg_nonneg;[exact G0|exact M5]|exact B]. }
 assert (E0:0<=e) by (unfold e;apply Z.pow_nonneg;lia).
 assert (R0:0<=e*(2*(N*(2^16*x^4)))).
 { repeat apply Z.mul_nonneg_nonneg;try lia;apply Z.pow_nonneg;lia. }
 assert (H3:(e*(2*(N*(2^16*x^4))))*2^1785<=(e*(2*(N*(2^16*x^4))))*W)
   by (apply Z.mul_le_mono_nonneg_l;[exact R0|exact Bt]).
 replace (e*(2*2^1785)*(N*(2^16*x^4))) with (e*(2*(N*(2^16*x^4)))*2^1785) by ring.
 eapply Z.le_trans;[exact H3|]. eapply Z.le_trans;[|exact H1].
 replace (2^17*x^3*(N*(lam3^6*muL lam3^5))*bs*bp) with (2^17*x^3*N*(lam3^6*muL lam3^5)*(bs*bp)) by ring.
 eapply Z.le_trans;[|exact H2]. apply Z.eq_le_incl. unfold W. ring.
Qed.
