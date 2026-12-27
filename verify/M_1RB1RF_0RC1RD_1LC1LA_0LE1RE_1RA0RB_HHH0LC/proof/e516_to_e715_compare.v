(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d31_to_e16_pi e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e239_to_e506_start e246_to_h10_exit e27_to_e28_merge e27_to_xv8_fall e290_to_e549_weight e305_to_e311_small e309_factors_to_numbers e30_to_e40_chk
 e313_to_e593_input e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e83_to_e89_tokj
 e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e516_order.
Import lin3e27_geo lin3e504_hist lin3e38_k2 lin3e504_age lin3e512_range lin3e508_dist lin3e511_scale lin3e35_kap lin3e511_price lin3e511_rem
 lin3e39_link lin3e516_origin lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque c2K lin3e227_relay.balanceAt lin3h16_e512_range.payout lin3h16_e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap
 kap2K aged lin3h15_e504_hist.due lin3e223_place.upperP lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi
 lin3e27_law.CD lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3.
Definition odd_at n x := exists z, x=p4 n*(1+2*z).
Lemma odd_times n m x y : odd_at n x -> odd_at m y -> odd_at (n+m) (x*y).
Proof.
 intros [a ->] [b ->]. exists (a+b+2*a*b). rewrite quad_plus. ring.
Qed.
Lemma odd_unit n x y : odd_at 0 x -> odd_at n y -> odd_at n (x*y).
Proof. exact (odd_times 0 n x y). Qed.
End lin3e516_order.

Module lin3e516_digit.
Import Individual62 ES_v3 lin3e9_inv lin3e27_geo List Arith Lia NArith ZArith Bool lin3e92_crossz lin3e508_dist lin3e511_scale lin3e515_fund
 lin3e238_poly lin3e238_range lin3e39_inst lin3e516_order lin3e93_sweep Znumtheory Zpow_facts ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3h16_e512_range.payout lin3h16_e507_seq.fee lin3e257_div.token lin3e257_div.bill
 lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due lin3e223_place.upperP lin3e9_unit.KR lin3e27_merge.OGc
 lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3e237_cycle.give3 lin3e237_cycle.cost3 lin3e237_affine.next3
 lin3e237_amount.budget3 lam3 kap3K.
Lemma factor_odd a : odd_at 0 (weight3*(10+(lam2-1)*lift3 a)).
Proof.
 apply odd_unit.
 - exists ((weight3-1)/2). reflexivity.
 - unfold lift3. set (z:=20406767589488497980346791654850573).
   set (l:=lam2-1).
   exists ((10+l*z-1)/2+l*weight3*(182732400497555046890463549491728778925113917440000*a^3-
     20896530011330347792631814939585029120*a^2-4779283425571622499648064*a+546539307002)).
   change ((10+l*z-1)/2) with 697068788529319010665602195669713459748306942. change (p4 0) with 1. unfold l,z,lam2,slope3. ring.
Qed.
Lemma odd_width n x w : odd_at n x -> ((p4 w | x) <-> (w<=n)%nat).
Proof.
 intros [z ->]. split.
 - intros [b E]. destruct (le_dec w n) as [W|W];[exact W|].
   replace w with (S (n+(w-S n)))%nat in E by lia.
   rewrite quad_step,quad_plus in E.
   assert (1+2*z=b*4*p4 (w-S n)).
   { apply (Z.mul_reg_l _ _ (p4 n));[pose proof (quad_pos n);lia|].
     rewrite E. ring. }
   lia.
 - intro H. replace n with (w+(n-w))%nat by lia.
   rewrite quad_plus. exists (p4 (n-w)*(1+2*z)). ring.
Qed.
Lemma class_divides j l k c x :
 (k+(l-1)*c) mod mZ j=0 -> rel_prime 4 (15*(l-1)) ->
 (x mod mZ j=c mod mZ j <-> (mZ j | 15*vL l k x)).
Proof.
 intros C O. pose proof (mZ_pos j) as M.
 apply Z.mod_divide in C;[|lia].
 assert (R:15*vL l k x=15*(k+(l-1)*c)+15*(l-1)*(x-c)) by (unfold vL;ring).
 rewrite R. split.
 - intro E. apply Z.divide_add_r;[apply Z.divide_mul_r;exact C|].
   apply Z.divide_mul_r. exists (x/mZ j-c/mZ j).
   pose proof (Z.div_mod x (mZ j) ltac:(lia)). pose proof (Z.div_mod c (mZ j) ltac:(lia)).
   rewrite Z.mul_sub_distr_r. lia.
 - intro E.
   apply div_mod_eq;[exact M| |apply Z.mod_mod;lia].
   replace (x-c mod mZ j) with (x-c+c/mZ j*mZ j) by (pose proof (Z.div_mod c (mZ j) ltac:(lia));lia).
   apply Z.divide_add_r;[|apply Z.divide_mul_r;apply Z.divide_refl].
   apply (Gauss _ (15*(l-1))).
   + replace (15*(l-1)*(x-c)) with (15*(k+(l-1)*c)+15*(l-1)*(x-c)-15*(k+(l-1)*c)) by ring.
     apply Z.divide_sub_r;[exact E|apply Z.divide_mul_r;exact C].
   + apply rel_prime_sym. unfold mZ. apply rel_prime_Zpower_r;[lia|apply rel_prime_sym;exact O].
Qed.
Lemma multiplier_coprime : rel_prime 4 (15*(lam3-1)).
Proof. apply Zgcd_1_rel_prime. reflexivity. Qed.
End lin3e516_digit.

Module lin3e555_class.
Import lin3e27_geo lin3e39_link lin3e39_inst lin3e40_l3 lin3e41_fin lin3e511_scale lin3e516_digit lin3e516_order lin3e9_inv lin3e555_age lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma upper_ticks : odd_at 16 lam3.
Proof. exists 40574743675927641144774706799077740. reflexivity. Qed.
Lemma upper_ages : odd_at 0 (muL lam3).
Proof. exists 697068788526768164716925467960110953636298750. reflexivity. Qed.
End lin3e555_class.

Module lin3e555_order.
Import lin3e27_geo lin3e39_inst lin3e550_gain lin3e40_l3 lin3e554_source lin3e554_guard lin3e511_scale lin3e555_age.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Definition gainAt l u j := muL l^Z.of_nat j*l^Z.of_nat (u-j).
Lemma gain_order l u j v k :
 2<=l -> (j<=u)%nat -> (k<=v)%nat -> (u<=v)%nat -> (j<=k)%nat ->
 gainAt l u j<=gainAt l v k.
Proof.
 intros L J B U I. unfold gainAt. transitivity (muL l^Z.of_nat j*l^Z.of_nat (v-j)).
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_r;lia.
 - replace (v-j)%nat with ((k-j)+(v-k))%nat by lia.
   replace (Z.of_nat k) with (Z.of_nat j+Z.of_nat (k-j)) by lia.
   rewrite Nat2Z.inj_add,!Z.pow_add_r by lia. rewrite Z.mul_assoc.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;unfold muL;lia|].
   apply Z.pow_le_mono_l. unfold muL. lia.
Qed.
Lemma measured_value ka u j :
 (j<=u)%nat -> vL lam3 (kap3K ka) (upperValue ka u j)=
 gainAt lam3 u j*vL lam3 (kap3K ka) (initialUpper ka).
Proof. intro J. rewrite age_at,age_mass by exact J. unfold gainAt. ring. Qed.
End lin3e555_order.

Module lin3e585_odd.
Import lin3e27_geo lin3e39_inst lin3e41_fin lin3e302_slope lin3e302_pure lin3e516_order lin3e566_weight lin3e579_speed lin3e93_sweep.
Local Open Scope Z_scope.
Lemma mu_odd l : odd_at 0 (muL l).
Proof. exists (2*l-2). change (p4 0) with 1. unfold muL. ring. Qed.
Lemma even_slope l a F : Z.Even l -> Z.Even a -> odd_at 0 (slope l a F).
Proof.
 intros [t T] [b B]. set (m:=muL l).
 destruct (mu_odd l) as [u E]. change (p4 0) with 1 in E. fold m in E.
 assert (M:m^2=1+2*(2*u+2*u^2)) by (rewrite E;ring).
 unfold slope. fold m. set (L:=lamNext l).
 exists ((L-1)*F*(a*(l*m^3)-(a+1+4*l)*m^2)+t*m^3+
   (b+2*l)*m^2+(2*u+2*u^2)+L*(2*m-b*m^2)).
 change (p4 0) with 1. rewrite T,B,M. ring.
Qed.
Lemma factor_odd_all P l : Z.Even l -> odd_at 0 (factor P l).
Proof.
 intro E. unfold factor,multiplier. apply odd_unit.
 - unfold spread. apply odd_unit.
   + exists (2*l). change (p4 0) with 1. ring.
   + destruct E as [t T]. exists (t*muL l). change (p4 0) with 1. rewrite T. ring.
 - apply even_slope;[exact E|exists (64*4^Z.of_nat P);ring].
Qed.
Theorem scale_digit i : odd_at (speed i) (lamT i).
Proof.
 induction i as [|i IH];[exists 521220;reflexivity|].
 rewrite lamT_S. unfold lamNext. rewrite Z.pow_2_r.
 replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
 apply odd_times;rewrite Z.mul_comm;apply odd_unit;[apply mu_odd|exact IH|apply mu_odd|exact IH].
Qed.
Lemma power_digit i t : odd_at (speed i*t) (lamT i^Z.of_nat t).
Proof.
 induction t as [|t H];[rewrite Nat.mul_0_r;exists 0;reflexivity|].
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (speed i*S t)%nat with (speed i+speed i*t)%nat by lia.
 exact (odd_times _ _ _ _ (scale_digit i) H).
Qed.
Theorem transfer_digit P i x n :
 odd_at n (15*x) -> odd_at (speed i*3+n) (15*childWeight P (lamT i) x).
Proof.
 intro X. unfold childWeight.
 rewrite (Z.mul_comm (factor _ _) _),Z.mul_assoc,Z.mul_comm.
 apply odd_unit;[exact (factor_odd_all _ _ (scale_even i))|].
 rewrite (Z.mul_comm (muL _) _),Z.mul_assoc,Z.mul_comm.
 apply odd_unit;[apply mu_odd|].
 rewrite (Z.mul_comm (lamT i^3)),Z.mul_assoc,Z.mul_comm.
 exact (odd_times _ _ _ _ (power_digit i 3) X).
Qed.
End lin3e585_odd.

Module lin3e715_compare.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e227_upper lin3e305_room lin3e309_factors lin3e547_product lin3e555_order
 lin3e9_unit.
Local Open Scope Z_scope.
Local Opaque increase startMass limitMass base_power lin3h17_e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
Lemma limit_floor k :
 (6<=k)%nat ->
 13*lam2*root_power k<=2*vL lam2 (kap2K k) (AP (upperP k)).
Proof.
 intro K. pose proof (kap_all k 0 ltac:(lia)) as B. change (0<=kap2K k) in B.
 pose proof (regPL k 1 ltac:(lia)) as R. change (RegSz (upperP k)) in R.
 rewrite (AP_R _ R). pose proof (L_A _ R). pose proof (n_A _ R).
 pose proof (lin3e38_sz.A_big _ R). unfold vL,root_power,lam2. lia.
Qed.
End lin3e715_compare.
