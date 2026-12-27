(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e213_to_e220_choice e224_to_e483_uniform e227_to_e335_child
 e229_to_e302_slope e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e267_to_e581_range
 e26_to_e485_digits e272_to_e317_one e272_to_e501_sheet e27_to_e38_up e290_to_e549_weight e305_to_e311_small e305_to_e568_ratio e30_to_e40_chk
 e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_e523_paid e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e491_to_e706_join
 e499_to_e512_hit e503_to_e538_tests e516_credit_to_credit e522_to_e566_weight e522_to_e567_amount e534_to_e575_words e537_to_e575_mod
 e547_to_h17_limit e554_to_e596_variation e645_to_x17_dig e84_to_zq_form e92_to_e509_factor h20_to_h30_restart h32_to_x21_row.
From L3 Require lin3x21_open.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e272_pass.
Import lin3e9_inv lin3e38_sz lin3e38_lvl lin3e40_w3 lin3e40_w4 lin3e41_tow lin3e41_fin lin3e267_law lin3e229_hit lin3e270_range lin3e254_series
 lin3e254_affine lin3e251_deposit lin3e271_full lin3e272_gate lin3e272_residue lin3e272_bounds lin3e272_lift.
Local Open Scope nat_scope. Local Open Scope N_scope. Local Open Scope Z_scope.
Definition fourth_Y ka v :=
 hitValue (front4 ka) (fourth_out ka v)
    (Z.of_N (train_cost (front4 ka) v (shift4 ka 1 v))).
Definition frozenPass n h k Y :=
 0<=Y /\ 2*Y<=5*4^Z.of_nat n /\
 frozenGate n h (S h) k (Z.to_N Y mod 4^N.of_nat (S (S h)))=true.
Local Opaque target mZ c4h hitValue hitCost PL lin3e9_unit.KR lin3e39_link.scG.
Theorem fourth_pass ka v k :
 (3<=ka)%nat -> series4 ka v 3 ->
 frozenLifts (contactWidth ka) (ka+9) k (target ka 1) ->
 frozenPass (contactWidth ka) (ka+9) k (fourth_Y ka v).
Proof.
 intros K H L. destruct (fourth_bounds ka v H) as (B & C & D & E & _).
 set (c:=shift4 ka 1 v) in *.
 assert (V:LvD (d4K ka 0 0 0)) by exact (lvg4_K ka K).
 pose proof (train_price _ v c V (proj1 B) C) as U.
 change (Z.of_N (train_cost (front4 ka) v c)=hitCost (front4 ka) v c) in U.
 assert (R:RegSz (front4 ka)) by (rewrite front_eq;exact (regPL ka _ K)).
 destruct (hit_band _ _ _ _ R B C D E) as [A G].
 unfold frozenPass,fourth_Y. fold c. rewrite U.
 rewrite <- (hit_closed _ _ _ _ R) in A,G. refine (conj A (conj G _)).
 apply (apply_lifts _ _ _ _ _ A L).
 pose proof (proj1 (proj1 (H 0%nat ltac:(lia)))) as T.
 pose proof (proj1 (proj1 (H 1%nat ltac:(lia)))) as W.
 change (v mod mZ (ka+9)=c4h ka) in T.
 change (c mod mZ (ka+9)=c4h ka) in W.
 rewrite c4h_eq in T,W.
 change (hitValue (sizeAt ka 1) (fourth_out ka v) (hitCost (sizeAt ka 1) v c)
    mod mZ (ka+9)=(5*target ka 1+19) mod mZ (ka+9)).
 exact (collision_residue ka 1 (ka+9) v c _ K (Hj9 ka K)
   ltac:(clear - K;pose proof (P3_ka ka K);lia) T W).
Qed.
End lin3e272_pass.

Module lin3e415_floor.
Import Znumtheory Zpow_facts lin3e27_geo lin3e39_inst lin3e39_sz lin3e302_slope lin3e302_pure lin3e305_room lin3e305_poly lin3e311_factor lin3e42_fast.
Local Open Scope Z_scope.
Lemma weight_floor l x V p k :
 2<=l -> 1<=x -> 1<=V -> 0<=p -> k<=V ->
 (lamNext l-1)*x+spread l*((l-1)*(64*x-18*p-17)+10*k)
 <=2^20*x^3*l^3*lamNext l^2*V.
Proof.
 intros L X H P K.
 pose proof (lamNext_ge l L) as A.
 destruct (spread_size _ L) as [B C].
 assert (F:l^4<=lamNext l).
 { unfold lamNext. replace (l^4) with ((l*l)^2) by ring.
   apply Z.pow_le_mono_l;unfold muL;nia. }
 set (M:=lamNext l) in *.
 assert (E:(l-1)*(64*x-18*p-17)+10*k<=74*l*x*V).
 { assert (l*x<=l*x*V) by nia. nia. }
 assert (G:spread l*((l-1)*(64*x-18*p-17)+10*k)<=2368*M*x*V).
 { eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_l;[exact B|exact E]|].
   eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[assert (0<l*x) by nia;nia|exact C]|].
   replace (32*l^3*(74*l*x*V)) with (2368*l^4*x*V) by ring.
   apply Z.mul_le_mono_nonneg_r;[lia|apply Z.mul_le_mono_nonneg_r;[lia|lia]]. }
 assert (J:(M-1)*x<=M*x*V) by
  (clear - A X H;replace (M*x*V) with (M*V*x) by ring;apply Z.mul_le_mono_nonneg_r;[lia|nia]).
 eapply Z.le_trans with (2369*M*x*V);[lia|].
 replace (2369*M*x*V) with (2369*x*1*M*V) by ring.
 clear - X L H A.
 apply Z.mul_le_mono_nonneg_r;[lia|].
 apply Z.mul_le_mono_nonneg.
 - rewrite Z.mul_1_r. lia.
 - apply Z.mul_le_mono_nonneg;[lia| |lia|apply (Z.pow_le_mono_r l 0);lia].
   apply Z.mul_le_mono_nonneg;[lia|lia|lia|].
   replace x with (x^1) at 1 by ring. apply Z.pow_le_mono_r;lia.
 - lia.
 - replace M with (M^1) at 1 by ring. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque factor lamNext.
Lemma link_floor P l k u r :
 RegA P -> 2<=l -> k<=vL l k u -> 1<=vL l k u ->
 vL (lamNext l) (kapLv l k P) r=factor P l*vL l k u ->
 4^Z.of_nat P<=r.
Proof.
 intros R L K V E.
 pose proof (kapLv_form l k P 0) as C. rewrite Z.mul_0_r,Z.add_0_r in C.
 rewrite <- (Z.sub_add_distr 0 4 (CONL P)),(cost_all P R) in C.
 replace (0-(18*Z.of_nat P+17-64*4^Z.of_nat P)) with
  (64*4^Z.of_nat P-18*Z.of_nat P-17) in C by ring. fold (spread l) in C.
 pose proof (weight_floor l (4^Z.of_nat P) (vL l k u) (Z.of_nat P) k L
   ltac:(apply (Z.pow_le_mono_r 4 0);lia) V ltac:(lia) K) as W.
 rewrite <-C in W.
 pose proof (Z.mul_le_mono_nonneg_r _ _ (vL l k u) ltac:(lia) (factor_floor P l L)) as A.
 rewrite <-E in A. unfold vL at 2 in A.
 apply Z.mul_le_mono_pos_l with (lamNext l-1);[pose proof (lamNext_ge _ L);lia|lia].
Qed.
End lin3e415_floor.

Module lin3ex6_open.
Local Open Scope nat_scope.
Definition openReady (ka:nat) : Prop := (74<ka)%nat -> (ka mod 4=1)%nat -> lin3x21_open.openTest ka=true.
End lin3ex6_open.

Module lin3x34_cap.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e35_kap lin3b1_jump lin3s7_blk lin3e41_tow lin3h30_ladder lin3e39_inst lin3e20_zone lin3e9_inv
 lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line lin3e229_hit
 lin3e580_sound lin3e581_paid lin3e581_range lin3e267_class lin3e270_range lin3h40_row lin3h41_class lin3h32_rows lin3h36_four lin3h41_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seedO ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation massF := lin3x34_four.massF.
Definition occThree (c:Z) : Prop := exists a b j, (3<=a /\ b<=2+2*a /\ j<=2+2*a)%nat /\ c=muL (lamT 2)^Z.of_nat j*lin3h30_ladder.coefAt (a+b) b.
Definition deepUnit (c:Z) : Prop := exists u k, (k+3<=u /\ 3*k<=2*u+2)%nat /\ c=lin3h30_ladder.coefAt u k.
Lemma deep_unit u k : (k+3<=u)%nat -> (3*k<=2*u+2)%nat -> deepUnit (lin3h30_ladder.coefAt u k).
Proof. intros A B. exists u,k. split;[lia|reflexivity]. Qed.
Lemma lamT_two : lamT 2=(lam3*muL lam3)^2.
Proof. reflexivity. Qed.
Lemma coef_three u0 k0 u k : (k0<=u0)%nat -> (k<=u)%nat ->
 cfL (lamT 2) u k*lin3h30_ladder.coefAt u0 k0=
 muL (lamT 2)^Z.of_nat k*lin3h30_ladder.coefAt ((u0-k0+2*(u-k))+(k0+2*(u-k))) (k0+2*(u-k)).
Proof.
 intros H0 H. rewrite !lin3h32_rows.cf_coef by lia. unfold lin3h32_line.cfL.
 replace (u0-k0+2*(u-k)+(k0+2*(u-k))-(k0+2*(u-k)))%nat with (u0-k0+2*(u-k))%nat by lia.
 replace (lamT 2^Z.of_nat (u-k)) with ((lam3*muL lam3)^Z.of_nat (2*(u-k))).
 2:{ rewrite lamT_two,<-Z.pow_mul_r by lia. f_equal. lia. }
 rewrite Z.pow_mul_l. rewrite (Nat2Z.inj_add (u0-k0)),(Nat2Z.inj_add k0),!Z.pow_add_r by lia.
 generalize (muL (lamT 2)^Z.of_nat k),(lam3^Z.of_nat (2*(u-k))),(muL lam3^Z.of_nat (2*(u-k))),(muL lam3^Z.of_nat k0),(lam3^Z.of_nat (u0-k0)),(lin3h22_values.wt 0). clear. intros. ring.
Qed.
Lemma occ_cf c0 u k : deepUnit c0 -> (3*k<=2*u+2)%nat -> occThree (cfL (lamT 2) u k*c0).
Proof.
 intros (u0 & k0 & H0 & ->) H. exists (u0-k0+2*(u-k))%nat,(k0+2*(u-k))%nat,k. split;[lia|].
 apply coef_three;lia.
Qed.
Lemma mass_three ka a b j v :
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(muL (lamT 2)^Z.of_nat j*lin3h30_ladder.coefAt (a+b) b*seedO ka)) ->
 vL (lamT 2) (kapT ka 2) v=massF ka a b j.
Proof.
 intros ->. unfold lin3x34_four.massF. rewrite (lin3h32_rows.cf_coef (a+b) b) by lia. unfold lin3h32_rows.W2.
 generalize (muL (lamT 2)^Z.of_nat j),(factor (upstairs ka) lam3),(factor (upperP ka) lam2),(cfL lam3 (a+b) b),(lin3h22_values.wt 0),(seedO ka). clear. intros. ring.
Qed.
Theorem three_ok ka w c v : (6<=ka)%nat -> occThree c ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seedO ka)) ->
 lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka -> okG (e4 ka w) v.
Proof.
 intros K (a & b & j & H & ->) M B. split;[exact B|].
 exact (lin3x34_four.marker_four ka a b j v K ltac:(lia) (mass_three _ _ _ _ _ M) B).
Qed.
Theorem three_hit ka c0 u k b c d : (7<=ka)%nat -> deepUnit c0 -> (3*k<=2*u+2)%nat ->
 vL (lamT 2) (kapT ka 2) b=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(cfL (lamT 2) u k*c0*seedO ka)) ->
 vL (lamT 2) (kapT ka 2) c=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(cfL (lamT 2) (S u) k*c0*seedO ka)) ->
 0<=hitY (PL ka 3) b c d -> lin3e581_paid.accepts (PL ka 3) (hitY (PL ka 3) b c d).
Proof.
 intros K (u0 & k0 & H0 & ->) H Mb Mc Y. rewrite coef_three in Mb,Mc by lia. apply mass_three in Mb. apply mass_three in Mc.
 replace (u0-k0+2*(S u-k))%nat with (u0-k0+2*(u-k)+2)%nat in Mc by lia. replace (k0+2*(S u-k))%nat with (k0+2*(u-k)+2)%nat in Mc by lia.
 destruct (lin3x34_four.frozen_four ka (u0-k0+2*(u-k)) (k0+2*(u-k)) k b c d K ltac:(lia) Mb Mc Y) as [h G].
 exists h,h,0%nat. unfold lin3e580_sound.allGate,lin3e273_merge.gate. unfold lin3e575_fit.size4 in G.
 change (2*S (PL ka 3)+2)%nat with (2*S (Pnx (upstairs ka))+2)%nat. change (PL ka 3) with (Pnx (upstairs ka)). rewrite G.
 rewrite !Bool.orb_true_r. reflexivity.
Qed.
Lemma len_wide n : (1365+4*N.of_nat n<=lin3b1_jump.LpN (5+n))%N.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite Nat.add_succ_r,lin3s7_blk.LpN_S. lia. Qed.
End lin3x34_cap.

Module lin3ex6_wave.
Import Zpow_facts lin3e35_kap lin3e35_hcr lin3e93_sweep lin3e41_tow lin3h30_ladder lin3e20_zone lin3e9_inv lin3e27_geo lin3h22_values lin3e302_slope
 lin3e302_pure lin3e39_ncfz lin3h32_line lin3e229_hit lin3e581_range lin3e267_law lin3h40_row Znumtheory lin3e581_paid lin3e40_w3 lin3e40_x
 lin3e38_lvl lin3e39_inst lin3e267_class lin3e269_middle lin3e270_range lin3e567_pair lin3e522_origin lin3e522_turn lin3e567_size lin3e538_size
 lin3e522_width lin3e516_credit lin3e510_size lin3e511_scale lin3e508_dist lin3h41_class lin3ex6_clear lin3ex6_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation okG := lin3h32_line.okG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation residue := lin3e267_law.residue.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Notation factor := lin3e302_pure.factor.
Local Notation spread := lin3e302_slope.spread.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Fixpoint zz (i:nat) : nat := match i with O => 74 | S n => 4*zz n+2 end.
Definition vv (i:nat) : nat := 2^(i+4).
Lemma lam_low i : 4<=lamT i. Proof. induction i as [|i IH];[vm_compute;discriminate|]. cbn [lamT]. unfold lamNext,muL. nia. Qed.
Lemma mu_low i : 13<=muL (lamT i). Proof. pose proof (lam_low i). unfold muL. lia. Qed.
Lemma lam_high i : lamT (S i)<=p4 (zz i).
Proof.
 induction i as [|i IH];[vm_compute;discriminate|]. change (lamT (S (S i))) with (lamNext (lamT (S i))). cbn [zz]. pose proof (lam_low (S i)) as L.
 rewrite Nat.add_comm,quad_plus. change (p4 2) with 16. replace (4*zz i)%nat with (zz i+zz i+(zz i+zz i))%nat by lia. rewrite !quad_plus.
 set (l:=lamT (S i)) in *. set (q:=p4 (zz i)) in *. unfold lamNext,muL. rewrite Z.pow_2_r.
 assert (A:0<=l*(4*l-3)<=4*(q*q)) by nia. transitivity ((4*(q*q))*(4*(q*q)));[apply Z.mul_le_mono_nonneg;lia|]. replace (4*(q*q)*(4*(q*q))) with (16*(q*q*(q*q))) by ring. lia.
Qed.
Lemma lam_div i : (p4 (vv i) | lamT (S i)).
Proof.
 induction i as [|i [q Q]].
 - exists (lamT 1/p4 16). vm_compute. reflexivity.
 - change (lamT (S (S i))) with (lamNext (lamT (S i))). unfold lamNext. rewrite Z.pow_2_r,Q.
   replace (vv (S i)) with (vv i+vv i)%nat by (unfold vv;cbn [Nat.add Nat.pow];lia). rewrite quad_plus.
   exists (q*muL (q*p4 (vv i))*(q*muL (q*p4 (vv i)))). ring.
Qed.
Lemma vv_low i : (16<=vv i)%nat. Proof. unfold vv. rewrite Nat.add_comm,Nat.pow_add_r. pose proof (Nat.pow_nonzero 2 i ltac:(lia)). change (2^4)%nat with 16%nat. lia. Qed.
Lemma vv_zz i : (vv i<=zz i)%nat. Proof. induction i as [|i IH];[vm_compute;lia|]. unfold vv in *. cbn [Nat.add Nat.pow zz] in *. lia. Qed.
Lemma quad_pow a n : p4 a^Z.of_nat n=p4 (a*n).
Proof. rewrite !p4_eq,<-Z.pow_mul_r by lia. f_equal. lia. Qed.
Lemma cf_size i u k e : (k<=u)%nat -> (e=u-k)%nat -> (k<=2*e+2)%nat -> 1<=cfL (lamT (S i)) u k<=p4 ((zz i+1)*(3*e+2)) /\ (p4 (vv i*e) | cfL (lamT (S i)) u k).
Proof.
 intros H E K. pose proof (lam_low (S i)) as L. pose proof (mu_low (S i)) as Mu. pose proof (lam_high i) as U.
 unfold lin3h32_line.cfL. rewrite <-E.
 assert (A:1<=muL (lamT (S i))^Z.of_nat k<=p4 ((zz i+1)*k)).
 { split;[pose proof (Z.pow_pos_nonneg (muL (lamT (S i))) (Z.of_nat k) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. split;[lia|].
   rewrite Nat.add_1_r,quad_step. unfold muL. lia. }
 assert (B:1<=lamT (S i)^Z.of_nat e<=p4 (zz i*e)).
 { split;[pose proof (Z.pow_pos_nonneg (lamT (S i)) (Z.of_nat e) ltac:(lia) ltac:(lia));lia|]. rewrite <-quad_pow. apply Z.pow_le_mono_l. lia. }
 split;[split|].
 - revert A B. generalize (muL (lamT (S i))^Z.of_nat k),(lamT (S i)^Z.of_nat e). clear. intros. nia.
 - apply (Z.le_trans _ (p4 ((zz i+1)*k)*p4 (zz i*e))).
   + apply Z.mul_le_mono_nonneg;(clear - A B;lia).
   + rewrite <-quad_plus. apply quad_le. clear - K. nia.
 - apply Z.divide_mul_r. destruct (lam_div i) as [q Q]. rewrite Q,Z.pow_mul_l,quad_pow. apply Z.divide_factor_r.
Qed.
Definition gain0 (l:Z) : Z := (1+4*l)*muL l^2+l*muL l^3+4*muL l*lamNext l.
Lemma factor_mod P l : exists z,factor P l=spread l*gain0 l+z*4^Z.of_nat P.
Proof.
 unfold factor,lin3e302_pure.multiplier. assert (F5:4^Z.of_nat (2*P+5)=1024*(4^Z.of_nat P*4^Z.of_nat P)).
 { replace (Z.of_nat (2*P+5)) with (5+(Z.of_nat P+Z.of_nat P)) by lia. rewrite !Z.pow_add_r by lia. reflexivity. }
 rewrite F5. generalize (4^Z.of_nat P). intro p. unfold lin3e302_slope.slope,gain0. cbv zeta. generalize (spread l),(muL l),(lamNext l). intros s m L.
 exists (s*((L-1)*2*(1024*p)*(128*p*(l*m^3)-(128*p+1+4*l)*m^2)+128*m^2-L*128*m^2)). ring.
Qed.
Lemma spread_split l : lamNext l-1=(l-1)*spread l. Proof. unfold lamNext,lin3e302_slope.spread,muL. ring. Qed.
Lemma gain_size i : 1<=gain0 (lamT (S i))<=p4 (5*zz i+5).
Proof.
 pose proof (lam_low (S i)) as L. pose proof (lam_high i) as U. set (l:=lamT (S i)) in *. set (q:=p4 (zz i)) in *.
 assert (M:1<=muL l<=4*l) by (unfold muL;lia). set (m:=muL l) in *.
 assert (M2:1<=m^2<=16*l^2) by (rewrite !Z.pow_2_r;nia).
 assert (M3:1<=m^3<=64*l^3) by (split;[pose proof (Z.pow_pos_nonneg m 3 ltac:(lia) ltac:(lia));lia|replace (64*l^3) with ((4*l)^3) by ring;apply Z.pow_le_mono_l;lia]).
 assert (N:1<=lamNext l<=16*l^4) by (unfold lamNext;fold m;replace ((l*m)^2) with (l^2*m^2) by ring;replace (16*l^4) with (l^2*(16*l^2)) by ring;assert (1<=l^2) by (rewrite Z.pow_2_r;nia);split;[nia|apply Z.mul_le_mono_nonneg_l;lia]).
 assert (P2:1<=l^2) by (rewrite Z.pow_2_r;nia). assert (P3:l^3=l*l^2) by ring. assert (P4:l^4=l*(l*l^2)) by ring. assert (P5:l^5=l*(l*(l*l^2))) by ring.
 split.
 - unfold gain0. fold m. assert (0<=(1+4*l)*m^2) by (apply Z.mul_nonneg_nonneg;lia). assert (0<=l*m^3) by (apply Z.mul_nonneg_nonneg;(clear - L M3 l m;lia)). assert (1<=m*lamNext l) by nia. (clear - H1 L M l m; lia).
 - apply (Z.le_trans _ (1024*l^5)).
   + unfold gain0. fold m.
     assert (X1:(1+4*l)*m^2<=(5*l)*(16*l^2)) by (apply Z.mul_le_mono_nonneg;lia).
     assert (X2:l*m^3<=l*(64*l^3)) by (apply Z.mul_le_mono_nonneg_l;lia).
     assert (X3:m*lamNext l<=(4*l)*(16*l^4)) by (apply Z.mul_le_mono_nonneg;lia).
     assert (Y1:l^2*l<=l^5) by (rewrite P5;(clear - L M M2 N X1 X2 X3 l m; nia)). assert (Y2:l^4<=l^5) by (rewrite P5,P4;(clear - L M N l m; nia)).
     replace ((5*l)*(16*l^2)) with (80*(l^2*l)) in X1 by ring. replace (l*(64*l^3)) with (64*l^4) in X2 by ring. replace ((4*l)*(16*l^4)) with (64*l^5) in X3 by ring. lia.
   + rewrite quad_plus. change (p4 5) with 1024. replace (5*zz i)%nat with (zz i*5)%nat by lia. rewrite <-quad_pow. change (Z.of_nat 5) with 5. fold q.
     pose proof (Z.pow_le_mono_l l q 5 ltac:(lia)). lia.
Qed.
Lemma waved_mul ka i h M B x : waved ka i h M B -> waved ka i h (x*M) (x*B).
Proof. intros [q Q]. exists (x*q). unfold wave in *. rewrite <-Z.mul_assoc,<-Q. ring. Qed.
Lemma waved_up ka i h M B : (S h<=sizeAt ka i)%nat -> waved ka i h M B -> waved ka (S i) h (factor (sizeAt ka i) (lamT (S i))*M) (gain0 (lamT (S i))*B).
Proof.
 intros H [q Q]. destruct (factor_mod (sizeAt ka i) (lamT (S i))) as [z Z0].
 assert (D:exists y,4^Z.of_nat (sizeAt ka i)=y*mZ h) by (exists (p4 (sizeAt ka i-S h));rewrite mZ_p4,<-p4_eq,(p4_split (S h) _ H);ring). destruct D as [y Y].
 exists (spread (lamT (S i))*gain0 (lamT (S i))*q+z*y*M). change (lamT (S (S i))) with (lamNext (lamT (S i))). rewrite Z0,Y,spread_split. unfold wave in *.
 transitivity (spread (lamT (S i))*gain0 (lamT (S i))*(q*mZ h)+z*y*M*mZ h);[|ring]. rewrite <-Q. ring.
Qed.
Definition roomy (i t r:nat) (B:Z) : Prop :=
 (4*i+20<=t<=r)%nat /\ 1<=B /\ (p4 t | B) /\ 1048576*B<=p4 r /\ p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))<=p4 t /\ p4 (2*i+20)*powZ 10 i<=p4 t.
Definition carried (ka i:nat) (W:Z) : Prop := exists t r B,roomy i t r B /\ forall h,(2*S (h+2)<=P0K ka)%nat -> waved ka i h W B.
Lemma quad_above n : Z.of_nat n+1<=p4 n.
Proof. induction n as [|n IH];[vm_compute;discriminate|]. rewrite quad_step. lia. Qed.
Lemma quad_steep v e : (4<=v)%nat -> (1<=e)%nat -> 256*(Z.of_nat e+5)<=6*p4 (v*e).
Proof.
 intros V E. pose proof (quad_le (4*e) (v*e) ltac:(nia)) as Q. enough (256*(Z.of_nat e+5)<=6*p4 (4*e)) by lia. clear - E.
 induction E as [|e E IH];[vm_compute;discriminate|]. replace (4*S e)%nat with (S (S (S (S (4*e))))) by lia. rewrite !quad_step. lia.
Qed.
Lemma roomy_marker i t r B u k : roomy i t r B -> (3*k<=2*u+2)%nat -> (k<=u)%nat -> exists t' r',(t<=t')%nat /\ (t'<=r')%nat /\ (r+2<=r')%nat /\
 1<=cfL (lamT (S i)) u k*B /\ (p4 t' | cfL (lamT (S i)) u k*B) /\ 1048576*((1+4*lamT (S i))*(cfL (lamT (S i)) u k*B))<=p4 r' /\ p4 (2*i+20)*Z.of_nat r'<=p4 t' /\ p4 (2*i+20)*powZ 10 i<=p4 t'.
Proof.
 intros (Tr & B1 & Dv & Br & Rm & Tn) K KU. set (e:=(u-k)%nat). destruct (cf_size i u k e KU eq_refl ltac:(unfold e;lia)) as (C & Cd).
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2. pose proof (lam_high i) as LH. pose proof (lam_low (S i)) as LL.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2)+(zz i+2))%nat. set (cf:=cfL (lamT (S i)) u k) in *.
 split;[lia|]. split;[(clear - Cd Dv K Tr V1 V2 cf e;nia)|]. split;[lia|]. split;[nia|]. split;[|split;[|split]].
 - rewrite quad_plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
 - rewrite !quad_plus. change (p4 2) with 16. replace (1048576*((1+4*lamT (S i))*(cf*B))) with ((1048576*B)*(cf*(1+4*lamT (S i)))) by ring.
   rewrite <-(Z.mul_assoc (p4 r)). apply Z.mul_le_mono_nonneg;[(clear - B1 Cd Dv cf e;lia)|exact Br|apply Z.mul_nonneg_nonneg;(clear - C Cd Dv LL cf e;lia)|]. apply Z.mul_le_mono_nonneg;lia.
 - assert (X:Z.of_nat (r+(zz i+1)*(3*e+2)+(zz i+2))<=Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+1)) by (clear;nia).
   assert (Y:Z.of_nat e+1<=p4 (vv i*e)) by (pose proof (quad_above (vv i*e)) as Q;clear - Q V2;nia).
   rewrite (quad_plus t). pose proof (quad_pos (2*i+20)) as P0. pose proof (quad_pos t) as P1.
   apply (Z.le_trans _ (p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+1))).
   + rewrite <-Z.mul_assoc. apply Z.mul_le_mono_nonneg_l;lia.
   + apply Z.mul_le_mono_nonneg;(clear - Cd Dv P0 Rm Y cf e;lia).
 - rewrite (quad_plus t). pose proof (quad_pos (vv i*e)) as P0. pose proof (quad_pos t). (clear - Cd Dv H K KU P0 Tn V1 V2 cf e; nia).
Qed.
Lemma p0_room ka t r : (6<=ka)%nat -> (12<=t<=ka)%nat -> 1048576*Z.of_nat r<=p4 t -> (t<=r)%nat -> (2*S (ka+r-1+2)<=P0K ka)%nat.
Proof.
 intros K T R H. pose proof (lK_Z ka ltac:(lia)) as L. rewrite <-p4_eq in L.
 pose proof (quad_le t ka ltac:(lia)) as Q. pose proof (lin3e510_spans.scale_bound ka K) as S0. unfold P0K. lia.
Qed.
Lemma widths_all ka i : (6<=ka)%nat -> (i<=200+ka)%nat -> (2*S (childH ka i+2)<=P0K ka)%nat /\ (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof.
 intros K I. pose proof (lin3x34_cap.len_wide (ka-6)) as L. replace (5+(ka-6))%nat with (ka-1)%nat in L by lia.
 unfold childH,span,PbK. cbn [PL]. unfold Pnx,PK,P0K,lK. lia.
Qed.
Lemma carry_mass ka i e W c v : dlam e=lamT (S i) -> dkap e=kapT ka (S i) -> massG e W c v -> vL (lamT (S i)) (kapT ka (S i)) v=c*W.
Proof. unfold massG. intros -> -> H. exact H. Qed.
Lemma valid_two ka cl i : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> LvD (descriptor ka i cl (span ka i) 0 0 0).
Proof.
 intros K I Cl. destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2). unfold childH in *.
 destruct Cl as [(-> & ->)|(I3 & ->)].
 - replace (span ka 2) with (ka+11)%nat by (unfold span;lia). exact (lin3e267_class.fifth_ok ka 0 0 0 ltac:(lia)).
 - apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
   exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
Lemma marker_cases ka i W u k : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 (exists t r B,(t<=ka)%nat /\ (2*i+10<=t)%nat /\ (12<=t<=r)%nat /\ fits i t r ((1+4*lamT (S i))*B) /\ fits i t r B /\ waved ka i (ka+r-1) (cfL (lamT (S i)) u k*W) B /\
   waved ka i (ka+r-1) (cfL (lamT (S i)) (S u) k*W) (lamT (S i)*B)) \/
 ((mZ (childH ka i) | (lamT (S i)-1)*0+15*0+cfL (lamT (S i)) u k*W) /\ (mZ (childH ka i) | cfL (lamT (S i)) (S u) k*W)).
Proof.
 intros K I (t & r & B & Rm & Wv) Hk Hu. destruct (roomy_marker i t r B u k Rm Hk Hu) as (t' & r' & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
 destruct Rm as (Tr & _). pose proof (lam_low (S i)) as LL.
 assert (Next:cfL (lamT (S i)) (S u) k=lamT (S i)*cfL (lamT (S i)) u k).
 { unfold lin3h32_line.cfL. replace (Z.of_nat (S u-k)) with (Z.of_nat (u-k)+1) by lia. rewrite Z.pow_add_r,Z.pow_1_r by lia. ring. }
 set (cf:=cfL (lamT (S i)) u k) in *. rewrite Next.
 assert (Big:p4 12*p4 (2*i+8)=p4 (2*i+20)) by (rewrite <-quad_plus;f_equal;lia). change (p4 12) with 16777216 in Big.
 assert (Pw:0<=powZ 10 i) by (unfold powZ;apply Z.pow_nonneg;lia). pose proof (quad_pos (2*i+8)) as P8.
 destruct (le_dec (ka+2*i+9) t') as [Far|Near].
 - right. set (h:=childH ka i). destruct (widths_all ka i K ltac:(lia)) as (W0 & _ & _). fold h in W0.
   assert (Sh:S h=(ka+2*i+9)%nat) by (unfold h,childH,span;lia).
   assert (D0:(mZ h | cf*B)) by (rewrite mZ_p4;apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split (S h) t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   assert (D1:(mZ h | cf*W)).
   { pose proof (waved_mul ka i h W B cf (Wv h W0)) as [q Q]. destruct D0 as [q0 Q0]. unfold wave in Q. rewrite Q0 in Q.
     exists (q-(lamT (S i)-1)*(87+30*p4 ka)*q0). rewrite Z.mul_sub_distr_r,<-Q. ring. }
   split;[destruct D1 as [q Q];exists q;lia|]. rewrite <-Z.mul_assoc. apply Z.divide_mul_r. exact D1.
 - left. set (t1:=Nat.min t' ka). exists t1,r',(cf*B).
   assert (T1:(t1<=ka)%nat) by (clear - A5 cf t1;lia). assert (T2:(2*i+12<=t1)%nat) by lia. assert (T3:(t1<=r')%nat) by lia.
   assert (T4:p4 t'<=p4 (2*i+8)*p4 t1) by (rewrite <-quad_plus;apply quad_le;lia).
   assert (Q1:1048576*Z.of_nat r'<=p4 t1).
   { rewrite <-Big in A7. apply (Z.mul_le_mono_pos_l _ _ (p4 (2*i+8)) P8). apply (Z.le_trans _ (p4 t'));[|exact T4].
     apply (Z.le_trans _ (16777216*p4 (2*i+8)*Z.of_nat r'));[|exact A7]. pose proof (Zle_0_nat r'). (clear - A1 A2 A3 A5 H I K Near P8 T2 T3 Tr cf t1; nia). }
   assert (Q2:1048576*powZ 10 i<=p4 t1).
   { rewrite <-Big in A8. apply (Z.mul_le_mono_pos_l _ _ (p4 (2*i+8)) P8). apply (Z.le_trans _ (p4 t'));[|exact T4].
     apply (Z.le_trans _ (16777216*p4 (2*i+8)*powZ 10 i));[|exact A8]. (clear - A1 A2 A3 A5 I K Near P8 Pw Q1 T3 Tr cf t1; nia). }
   assert (Dv:(p4 t1 | cf*B)) by (apply (Z.divide_trans _ (p4 t'));[rewrite (p4_split t1 t' ltac:(lia));apply Z.divide_factor_l|exact A5]).
   pose proof (p0_room ka t1 r' K ltac:(clear - A1 A5 Dv I Near T1 Tr cf t1;lia) Q1 T3) as W0. pose proof (waved_mul ka i _ W B cf (Wv _ W0)) as Wc.
   split;[exact T1|]. split;[lia|]. split;[lia|]. split;[|split;[|split]].
   + split;[lia|]. split;[(clear - A4 I LL cf; nia)|]. split;[apply Z.divide_mul_r;exact Dv|]. split;[exact A6|]. split;[exact Q1|exact Q2].
   + split;[lia|]. split;[exact A4|]. split;[exact Dv|]. split;[(clear - A4 A6 I LL cf; nia)|]. split;[exact Q1|exact Q2].
   + exact Wc.
   + rewrite <-Z.mul_assoc. apply waved_mul. exact Wc.
Qed.
Theorem carried_ok ka i cl h0 kc jc kk W u k v : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> carried ka i W ->
 (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 let e:=descriptor ka i cl h0 kc jc kk in massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e -> okG e v.
Proof.
 intros K I Cl Cr Hk Hu e M Bd. pose proof (carry_mass ka i e W _ v eq_refl eq_refl M) as M'.
 destruct (marker_cases ka i W u k K I Cr Hk Hu) as [(t & r & B & T1 & T2 & T3 & _ & F & Wv & _)|(D & _)].
 - exact (own_okG ka i t r B K ltac:(lia) T1 F T2 _ v Wv M' cl h0 kc jc kk Cl Bd).
 - destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2). pose proof (valid_two ka cl i K I Cl) as HD.
   assert (Sp:(span ka i<=childH ka i)%nat) by (unfold childH;lia).
   assert (R:v mod mZ (span ka i)=residue ka (span ka i) i).
   { apply (upper_class ka i cl (childH ka i) 0 0 0 (span ka i) (cfL (lamT (S i)) u k*W) 1 v ltac:(lia) ltac:(lia)).
     - destruct D as [q Q]. exists (15*q*p4 (childH ka i-span ka i)). rewrite (mZ_p4 (childH ka i)),(p4_split (S (span ka i)) (S (childH ka i)) ltac:(lia)) in Q.
       replace (S (childH ka i)-S (span ka i))%nat with (childH ka i-span ka i)%nat in Q by lia. rewrite mZ_p4. lia.
     - unfold massG. cbn [dlam dkap lin3e267_class.descriptor]. rewrite M',Z.mul_1_l. reflexivity. }
   exact (lin3h41_ok.ok_class (descriptor ka i cl (span ka i) 0 0 0) v HD eq_refl eq_refl ltac:(change (4<=sizeAt ka i)%nat;pose proof (sizes_grow ka i);pose proof (P3_ka ka ltac:(lia));unfold sizeAt in *;lia) Bd R).
Qed.
Theorem carried_hit ka i cl h0 kc jc kk W u k b c d : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 let e:=descriptor ka i cl h0 kc jc kk in massG e W (cfL (dlam e) u k) b -> massG e W (cfL (dlam e) (S u) k) c ->
 0<=hitY (dP e) b c d -> lin3e581_paid.accepts (dP e) (hitY (dP e) b c d).
Proof.
 intros K I Cr Hk Hu e Mb Mc Y. pose proof (carry_mass ka i e W _ b eq_refl eq_refl Mb) as Mb'. pose proof (carry_mass ka i e W _ c eq_refl eq_refl Mc) as Mc'.
 destruct (marker_cases ka i W u k K I Cr Hk Hu) as [(t & r & B & T1 & T2 & T3 & F & _ & Wv & Wn)|(D & Dn)].
 - replace ((1+4*lamT (S i))*B) with (B+4*(lamT (S i)*B)) in F by ring.
   exact (own_hit ka i t r B (lamT (S i)*B) K ltac:(lia) T1 F T2 _ _ b c d Wv Wn Mb' Mc' Y).
 - destruct (widths_all ka i K ltac:(lia)) as (_ & W1 & W2).
   assert (R:forall x w,(mZ (childH ka i) | x) -> vL (lamT (S i)) (kapT ka (S i)) w=x -> w mod mZ (childH ka i)=residue ka (childH ka i) i).
   { intros x w [q Q] E. apply (upper_class ka i cl (childH ka i) 0 0 0 (childH ka i) x 1 w ltac:(lia) W1).
     - exists (15*q). lia.
     - unfold massG. cbn [dlam dkap lin3e267_class.descriptor]. rewrite E,Z.mul_1_l. reflexivity. }
   assert (D':(mZ (childH ka i) | cfL (lamT (S i)) u k*W)) by (destruct D as [q Q];exists q;rewrite <-Q;ring).
   exact (lin3h40_row.upper_cert ka i b c d K ltac:(lia) W1 W2 (R _ _ D' Mb') (R _ _ Dn Mc') Y).
Qed.
Theorem carried_up ka i W u k : (6<=ka)%nat -> carried ka i W -> (3*k<=2*u+2)%nat -> (k<u)%nat ->
 carried ka (S i) (factor (sizeAt ka i) (lamT (S i))*(cfL (lamT (S i)) u k*W)).
Proof.
 intros K (t & r & B & (Tr & B1 & Dv & Br & Rm & Tn) & Wv) Hk Hu. set (e:=(u-k)%nat). assert (E1:(1<=e)%nat) by (unfold e;lia).
 destruct (cf_size i u k e ltac:(lia) eq_refl ltac:(unfold e;lia)) as (C & Cd). pose proof (gain_size i) as G.
 pose proof (vv_zz i) as V1. pose proof (vv_low i) as V2. set (cf:=cfL (lamT (S i)) u k) in *. set (g:=gain0 (lamT (S i))) in *.
 exists (t+vv i*e)%nat,(r+(zz i+1)*(3*e+2)+(5*zz i+5))%nat,(g*(cf*B)). split.
 - assert (V3:(16*1<=vv i*e)%nat) by (apply Nat.mul_le_mono;lia).
   assert (Zz:(vv i*e<=(zz i+1)*(3*e+2))%nat) by (apply Nat.mul_le_mono;lia).
   assert (P0:1<=cf*B) by (clear - C B1;nia).
   split;[lia|]. split;[clear - P0 G;nia|]. split;[|split;[|split]].
   + apply Z.divide_mul_r. rewrite quad_plus. destruct Cd as [q1 Q1]. destruct Dv as [q2 Q2]. exists (q1*q2). rewrite Q1,Q2. ring.
   + rewrite (quad_plus _ (5*zz i+5)),(quad_plus r). replace (1048576*(g*(cf*B))) with ((1048576*B)*cf*g) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia| |lia|lia]. apply Z.mul_le_mono_nonneg;lia.
   + replace (2*S i+20)%nat with (S (S (2*i+20))) by lia. rewrite !quad_step,(quad_plus t). pose proof (quad_steep (vv i) e ltac:(lia) E1) as St.
     pose proof (quad_pos (2*i+20)) as P1. pose proof (quad_pos (vv i*e)) as P2.
     assert (X:Z.of_nat (r+(zz i+1)*(3*e+2)+(5*zz i+5)+8*(zz (S i)+1))<=Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5)) by (cbn [zz];clear;nia).
     apply (Z.le_trans _ (16*p4 (2*i+20)*(Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5)))).
     * replace (4*(4*p4 (2*i+20))) with (16*p4 (2*i+20)) by ring. apply Z.mul_le_mono_nonneg_l;lia.
     * replace (16*p4 (2*i+20)*(Z.of_nat (r+8*(zz i+1))*(Z.of_nat e+5))) with (p4 (2*i+20)*Z.of_nat (r+8*(zz i+1))*(16*(Z.of_nat e+5))) by ring.
       apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Rm|lia|lia].
   + replace (2*S i+20)%nat with (S (S (2*i+20))) by lia. rewrite !quad_step,(quad_plus t). pose proof (quad_le 16 (vv i*e) ltac:(lia)) as Q. change (p4 16) with 4294967296 in Q.
     assert (Pn:powZ 10 (S i)=10*powZ 10 i) by (unfold powZ;rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;reflexivity). rewrite Pn.
     pose proof (quad_pos (2*i+20)) as P1. pose proof (quad_pos t) as P3. assert (Pw:0<=powZ 10 i) by (unfold powZ;apply Z.pow_nonneg;lia).
     replace (4*(4*p4 (2*i+20))*(10*powZ 10 i)) with (p4 (2*i+20)*powZ 10 i*160) by ring.
     apply Z.mul_le_mono_nonneg;[apply Z.mul_nonneg_nonneg;lia|exact Tn|lia|lia].
 - intros h H. apply waved_up.
   + pose proof (sizes_grow ka i) as Sg. pose proof (P3_u ka ltac:(lia)) as P. pose proof (lK_Z ka ltac:(lia)) as L. unfold sizeAt,P0K in *. lia.
   + apply waved_mul. exact (Wv h H).
Qed.
Lemma three_wave ka a b j h : (6<=ka)%nat -> (2*S (h+2)<=P0K ka)%nat -> (15 | lin3x34_four.walkO (2+2*a) b j) ->
 waved ka 1 h (lin3x34_four.massF ka a b j) (lin3x34_four.walkO (2+2*a) b j/15).
Proof.
 intros K W D. destruct (lin3e597_res.lift_regular ka a b j (h+2) K W) as (u & z & _ & R). cbv zeta in R.
 rewrite (lin3x34_four.mass_four ka a b j K),lin3x17_mark.mZ_two in R. set (w:=lin3x34_four.walkO (2+2*a) b j) in *.
 assert (S0:muL (lamT 2)^Z.of_nat j*tilt ka a b=16336*((87+30*p4 ka)*w)).
 { transitivity ((87+30*p4 ka)*walkScale (2+2*a) b j);[unfold tilt,variation,walkScale,scaled4,stretched;ring|].
   unfold w. rewrite lin3x34_four.walk_scaleO. ring. }
 rewrite S0 in R. set (m:=lin3x34_four.massF ka a b j) in *.
 assert (Q:(mZ h | 15*m+(lamT 2-1)*((87+30*p4 ka)*w))).
 { apply (Gauss _ 1021).
   - exists z. apply (Z.mul_reg_l _ _ 16);[lia|]. transitivity (15*(16336*m)+(lamT 2-1)*(16336*((87+30*p4 ka)*w)));[ring|]. rewrite R. ring.
   - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity. }
 destruct D as [q D]. rewrite D in *. rewrite Z.div_mul by lia. unfold waved,wave.
 apply (Gauss _ 15).
 - destruct Q as [y Y]. exists y. rewrite <-Y. ring.
 - rewrite mZ_p4,p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma quad_base d : (8<=d)%nat -> 768*(12000+439*Z.of_nat d)<=p4 (8*d-46).
Proof.
 intro D. induction D as [|d D IH];[vm_compute;discriminate|]. replace (8*S d-46)%nat with (S (S (S (S (S (S (S (S (8*d-46)))))))))%nat by lia. rewrite !quad_step. lia.
Qed.
Lemma mass_alg1 c f g x y : c*(f*(g*(x*y)))=f*(g*((c*x)*y)). Proof. ring. Qed.
Lemma mass_alg2 m f g x w y : f*(g*((m*(x*w))*y))=m*(f*(x*(g*(w*y)))). Proof. ring. Qed.
Theorem carried_four ka c0 u k : (6<=ka)%nat -> lin3x34_cap.deepUnit c0 -> (3*k<=2*u+2)%nat -> (k<=u)%nat ->
 carried ka 2 (factor (sizeAt ka 1) (lamT 2)*(cfL (lamT 2) u k*lin3h36_four.W4 ka c0)).
Proof.
 intros K Du Hk Hu. destruct (lin3x34_cap.occ_cf c0 u k Du Hk) as (a & b & j & H & E).
 set (d:=(2+2*a)%nat). pose proof (lin3x34_four.walk_sizeO d b j) as (S1 & S2). pose proof (lin3x34_four.walk_shapeO d b j) as (D15 & Dt). pose proof (gain_size 1) as G.
 set (rw:=walkWidth d b j) in *. set (w:=lin3x34_four.walkO d b j) in *. set (g:=gain0 (lamT 2)) in *. change (5*zz 1+5)%nat with 1495%nat in G.
 exists (lin3x34_four.spanO d),(rw+1+1495)%nat,(g*(w/15)). split.
 - destruct D15 as [q Q]. rewrite Q,Z.div_mul by lia. assert (Q1:1<=q) by lia.
   assert (Rw:(lin3x34_four.spanO d<=rw<=712+439*d)%nat).
   { unfold rw,walkWidth,width4,lin3x34_four.spanO. unfold ageWidth,reach_width,widthR,lin3h16_e511_scale.spanT,lin3h15_base.lineOg,lin3e368_origin.origin,lin3h15_base.irr. lia. }
   unfold roomy. split;[unfold lin3x34_four.spanO in *;unfold d;lia|]. split;[clear - Q1 G;nia|]. split;[|split;[|split]].
   + apply Z.divide_mul_r. apply (Gauss _ 15);[destruct Dt as [x X];exists x;rewrite <-X,Q;ring|]. rewrite p4_eq. apply rel_prime_sym,rel_prime_Zpower_r;[lia|]. apply Zgcd_1_rel_prime. reflexivity.
   + rewrite (quad_plus _ 1495),(quad_plus rw 1). change (p4 1) with 4. replace (1048576*(g*q)) with ((1048576*q)*g) by ring. apply Z.mul_le_mono_nonneg;(clear - Dt G Q S1 S2 d g rw w;lia).
   + change (zz 2) with 1194%nat. pose proof (quad_base d ltac:(unfold d;lia)) as Qb.
     replace (lin3x34_four.spanO d) with (24+(36+(8*d-46)))%nat by (unfold lin3x34_four.spanO,d;(clear - Dt H d w;lia)). change (2*2+20)%nat with 24%nat. rewrite (quad_plus 24),(quad_plus 36).
     pose proof (quad_pos 24). pose proof (quad_le 0 36 ltac:(lia)) as Q0. change (p4 0) with 1 in Q0. apply Z.mul_le_mono_nonneg_l;[lia|].
     assert (Y:Z.of_nat (rw+1+1495+8*(1194+1))<=768*(12000+439*Z.of_nat d)) by lia. clear - Y Qb Q0. nia.
   + change (2*2+20)%nat with 24%nat. change (powZ 10 2) with 100. pose proof (quad_le 28 (lin3x34_four.spanO d) ltac:(unfold lin3x34_four.spanO,d;lia)) as Qq.
     rewrite (quad_plus 24 4 : p4 28=_) in Qq. change (p4 4) with 256 in Qq. pose proof (quad_pos 24). lia.
 - intros h W0. pose proof (three_wave ka a b j h K W0 D15) as T. fold d in T. fold w in T.
   assert (M:cfL (lamT 2) u k*lin3h36_four.W4 ka c0=lin3x34_four.massF ka a b j).
   { unfold lin3h36_four.W4,lin3x34_four.massF. rewrite mass_alg1,E,(lin3h32_rows.cf_coef (a+b) b) by (clear - D15 Dt H d w;lia). unfold lin3h32_rows.W2. apply mass_alg2. }
   rewrite M. apply (waved_up ka 1);[|exact T].
   pose proof (sizes_grow ka 1) as Sg. pose proof (P3_u ka ltac:(clear - D15 Dt K d w;lia)) as P. pose proof (lK_Z ka ltac:(clear - D15 Dt K d w;lia)) as L. unfold sizeAt,P0K in *. clear - D15 Dt L P Sg W0 d w;lia.
Qed.
End lin3ex6_wave.

Module lin3h54_rect.
Import Znumtheory Zpow_facts lin3e41_tow lin3e39_inst lin3e20_zone lin3e9_inv lin3e27_geo lin3e302_pure lin3e38_lvl lin3e42_fast lin3e15_ucls
 lin3e39_ncfz lin3h32_line lin3e581_range lin3e267_class lin3e267_law lin3e270_range lin3h41_class lin3h41_ok lin3h41_four lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma small_T l Pp V B B1 : 2<=l -> 1<=B1 -> 0<=V -> 1024*B*V<=(l-1)*(4^Z.of_nat Pp)^4 -> 8192*l^8*B1<=B ->
 2^39*(l^7*V)*B1<=4^Z.of_nat (Pnx Pp).
Proof.
 intros L B1p V0 Sm HB.
 assert (YP:4^Z.of_nat (Pnx Pp)=65536*(4^Z.of_nat Pp)^4).
 { unfold Pnx. replace (Z.of_nat (4*Pp+8)) with (8+Z.of_nat Pp*4) by lia.
   rewrite Z.pow_add_r,Z.pow_mul_r by lia. reflexivity. }
 rewrite YP. change (2^39) with 549755813888.
 assert (X0:0<=(4^Z.of_nat Pp)^4) by (apply Z.pow_nonneg;apply Z.pow_nonneg;lia).
 set (X:=(4^Z.of_nat Pp)^4) in *.
 assert (L7:0<=l^7) by (apply Z.pow_nonneg;lia).
 assert (E8:l^8=l*l^7) by (change 8 with (Z.succ 7);rewrite Z.pow_succ_r by lia;reflexivity).
 rewrite E8 in HB. set (Y:=l^7) in *. clearbody X Y. clear - X0 L7 HB Sm V0 B1p L.
 assert (A:8192*(l*Y)*B1*(1024*V)<=B*(1024*V)) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (A2:l*(8388608*(Y*V*B1))<=l*X) by lia.
 assert (A3:8388608*(Y*V*B1)<=X) by (apply (Z.mul_le_mono_pos_l _ _ l);lia).
 lia.
Qed.
End lin3h54_rect.

Module lin3ex6_next.
Import Zpow_facts lin3e35_kap lin3e93_sweep lin3e41_tow lin3h30_ladder lin3e20_zone lin3e27_geo lin3h22_values lin3e302_slope lin3e302_pure
 lin3e42_fast lin3e15_ucls lin3e39_ncfz lin3h32_line lin3e581_range lin3e267_law Znumtheory lin3e40_x lin3e38_lvl lin3e39_inst lin3e267_class
 lin3e270_range lin3ex6_wave lin3h54_rect.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation towerD := lin3h51_adm.towerD.
Local Notation RloG := lin3e15_ucls.RloG.
Local Notation lamNext := lin3e27_geo.lamNext.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation factor := lin3e302_pure.factor.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Lemma widths_wide ka i : (6<=ka)%nat -> (i<=200+ka)%nat -> (2*S (childH ka i)<=PbK ka)%nat /\ (childH ka i<=PL ka 2)%nat.
Proof. intros K I. exact (proj2 (widths_all ka i K I)). Qed.
Lemma tower_wide ka i a b w : (6<=ka)%nat -> (3<=i<=200+ka)%nat -> LvD (lin3h51_adm.towerD ka i a b w).
Proof.
 intros K I. destruct (widths_wide ka i K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 apply lin3e267_class.valid_descriptor;[lia|lia|lia|exact (lin3e40_x.clsX_D _ (or_introl eq_refl))|].
 exact (lin3e270_complete.higher_windows ka i ltac:(lia) ltac:(lia)).
Qed.
Theorem next_bound e e1 V V0 v v0 B :
 let P:=dP e in let l:=dlam e in let k:=dkap e in
 dP e1=Pnx P -> dlam e1=lamNext l -> dkap e1=lin3e39_inst.kapLv l k P ->
 dM e1=(4^Z.of_nat (dP e1)-(12*Z.of_nat (dP e1)+16))/4 -> dlo e1<=4^Z.of_nat P ->
 RegA P -> 2<=l -> 0<=dkap e1 -> 1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 0<=V0<=V -> 4^Z.of_nat P<=v0 ->
 2^39*(l^7*V)*B<=4^Z.of_nat P ->
 dlo e1<=v<=dM e1 /\ 1024*B*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros P l k EP El Ek EM Lo R L K0 B1 M M0 VV Lo0 T.
 pose proof (lin3e302_positive.factor_pos P l L) as FP.
 assert (O:v0<=v).
 { assert (X:factor P l*V0<=factor P l*V) by (apply Z.mul_le_mono_nonneg_l;lia).
   rewrite <-M,<-M0 in X. unfold vL in X. pose proof (lin3e27_geo.lamNext_ge l L) as LG. rewrite El in *.
   apply (Z.mul_le_mono_pos_l _ _ (lamNext l-1));(clear - LG X l;lia). }
 rewrite El,Ek in M.
 destruct (lin3h41_ok.link_size P l k V v B L ltac:(rewrite <-Ek;exact K0) ltac:(clear - L VV l;lia) B1 M T) as (S1 & S2).
 split.
 - split;[lia|]. rewrite EM,EP.
   assert (YP:4^Z.of_nat (Pnx P)=65536*(4^Z.of_nat P)^4).
   { unfold Pnx. replace (Z.of_nat (4*P+8)) with (8+Z.of_nat P*4) by (clear - P;lia).
     rewrite Z.pow_add_r,Z.pow_mul_r by (clear - L P l;lia). reflexivity. }
   pose proof (lin3e305_room.wide_size (Pnx P) (proj2 (proj2 R))) as WS.
   assert (P4:0<=(4^Z.of_nat P)^4) by (apply Z.pow_nonneg;lia).
   apply Z.div_le_lower_bound;(clear - EP L P S1 WS YP l;lia).
 - rewrite El,Ek,M. exact S2.
Qed.
Theorem tower_bound ka i cl h kc jc kk a b w V V0 v v0 B B1 :
 let e:=descriptor ka i cl h kc jc kk in let e1:=towerD ka (S i) a b w in
 let P:=dP e in let l:=dlam e in
 (6<=ka)%nat -> (2<=i<=199+ka)%nat -> 1<=B1 ->
 0<=V0<=V -> 1024*B*V<=(l-1)*(4^Z.of_nat (lin3e38_lvl.PL ka (S i)))^4 -> 8192*l^8*B1<=B ->
 vL (dlam e1) (dkap e1) v=factor P l*V -> vL (dlam e1) (dkap e1) v0=factor P l*V0 -> 4^Z.of_nat P<=v0 ->
 dlo e1<=v<=dM e1 /\ 1024*B1*vL (dlam e1) (dkap e1) v<=(dlam e1-1)*(4^Z.of_nat P)^4.
Proof.
 intros e e1 P l K I B1p V0p Sm HB M M0 Lo0.
 assert (K3:(3<=ka)%nat) by (clear - K;lia).
 destruct (widths_wide ka (S i) K ltac:(lia)) as (W1 & W2). unfold childH in W1,W2.
 pose proof (lin3e267_class.next_descriptor ka i cl h kc jc kk ucb3 (span ka (S i)) a b w K3 ltac:(lia))
   as (EP & EL & EK & ER). fold e in EP,EL,EK,ER. change (descriptor ka (S i) ucb3 (span ka (S i)) a b w) with e1 in EP,EL,EK,ER.
 pose proof (regA_PL ka (S (S i)) K3) as R. change (lin3e38_lvl.PL ka (S (S i))) with P in R.
 assert (L2:2<=l) by (change (2<=lamT (S i));pose proof (lam_low (S i));(clear - H;lia)).
 pose proof (small_T l (lin3e38_lvl.PL ka (S i)) V B B1 L2 B1p ltac:(clear - ER L2 V0p e1 l;lia) Sm HB) as T.
 change (Pnx (lin3e38_lvl.PL ka (S i))) with P in T.
 apply (next_bound e e1 V V0 v v0 B1 EP EL EK eq_refl).
 - destruct R as ((Bd & _) & _). change (Z.of_N (RloG ucb3 (Pnx P))<=4^Z.of_nat P).
   pose proof (lin3e38_lvk.p4_lin P ltac:(clear - Bd P;lia)) as PL4. unfold RloG,Pnx. change (ub ucb3) with 3%N.
   clearbody P. clear - Bd PL4. lia.
 - exact R.
 - exact L2.
 - change (0<=kapT ka (S (S i))). exact (lin3e305_room.kap_all ka (S (S i)) K3).
 - exact B1p.
 - exact M.
 - exact M0.
 - exact V0p.
 - exact Lo0.
 - exact T.
Qed.
Lemma carried_chain ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 : (6<=ka)%nat -> carried ka i0 W0 ->
 forall j, carried ka (i0+j) (lin3i27_rect.WT ka i0 cl h0 kc0 jc0 kk0 fa fb fw W0 j).
Proof.
 intros K B. induction j as [|j IH].
 - rewrite Nat.add_0_r. exact B.
 - rewrite Nat.add_succ_r. cbn [lin3i27_rect.WT].
   destruct (lin3i27_rect.row_shape ka i0 cl h0 kc0 jc0 kk0 fa fb fw j) as (c & h & a & b & w & E). rewrite E.
   exact (carried_up ka (i0+j) _ 4 1 K IH ltac:(lia) ltac:(lia)).
Qed.
Lemma carried_first ka w : (6<=ka)%nat -> carried ka 2 (factor (dP (lin3h36_four.e4 ka w)) (lamT 2)*(cfL (lamT 2) 4 1*lin3h36_four.W4 ka (lin3h30_ladder.coefAt 4 1))).
Proof. intro K. exact (carried_four ka _ 4 1 K (lin3x34_cap.deep_unit 4 1 ltac:(lia) ltac:(lia)) ltac:(lia) ltac:(lia)). Qed.
End lin3ex6_next.

Module lin3ex6_rect.
Import Zpow_facts lin3e93_sweep lin3e41_tow lin3h30_ladder lin3h22_values lin3e302_slope lin3e302_pure lin3e42_fast lin3e39_ncfz lin3h32_line
 lin3e267_law Znumtheory lin3e40_w3 lin3e40_x lin3e39_inst lin3e267_class lin3e270_range lin3ex6_wave.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation descriptor := lin3e267_class.descriptor.
Local Notation sizeAt := lin3e270_range.sizeAt.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Theorem carried_rect ka i cl h0 kc jc kk W x U K : (6<=ka)%nat -> (2<=i<=200+ka)%nat -> (i=2%nat /\ cl=ucf3A \/ (3<=i)%nat /\ cl=ucb3) -> carried ka i W ->
 let e:=descriptor ka i cl h0 kc jc kk in LvD e -> 0<=W ->
 (forall u,(u<=U)%nat -> massG e W (dlam e^Z.of_nat u) (x u)) ->
 (forall u k v,(3*k<=2*u+2)%nat -> (u<=U)%nat -> (k<=K)%nat -> massG e W (cfL (dlam e) u k) v -> dlo e<=v<=dM e) ->
 lin3x17_row.rowRect e W x U K.
Proof.
 intros Ka I Cl Cr e HD HW Hin Bd. pose proof (sizes_grow ka i) as Sg. pose proof (P3_ka ka ltac:(lia)) as P3.
 split;[exact HD|]. split;[exact (regA_PL ka _ ltac:(lia))|]. split;[change (4<=sizeAt ka i)%nat;unfold sizeAt in *;lia|]. split;[exact (lam_low (S i))|].
 split;[exact HW|]. split;[exact Hin|]. split.
 - intros u k v H1 H2 H3 M. exact (carried_ok ka i cl h0 kc jc kk W u k v Ka I Cl Cr H1 ltac:(lia) M (Bd u k v H1 H2 H3 M)).
 - intros u k b c d H1 Mb Mc Y. exact (carried_hit ka i cl h0 kc jc kk W u k b c d Ka I Cr H1 ltac:(lia) Mb Mc Y).
Qed.
End lin3ex6_rect.

Module lin3h31_core.
Import Znumtheory Zpow_facts lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma vL_inj l k v w : 2<=l -> vL l k v=vL l k w -> v=w.
Proof. unfold vL. intros L E. assert (X:(l-1)*(v-w)=0) by lia. apply Z.mul_eq_0 in X. lia. Qed.
End lin3h31_core.

Module lin3h42_mass.
Import Znumtheory Zpow_facts lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e39_inst lin3e271_full lin3e34_tr lin3e27_geo lin3e525_tick
 lin3h22_values lin3h24_two lin3e257_div lin3e39_link lin3e302_pure lin3h32_line lin3h40_route lin3h41_mass lin3e549_error lin3e549_fee
 lin3e549_weight lin3h31_core.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Section RowRect.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variable U K : nat.
Local Notation P := (dP e).
Local Notation l := (dlam e).
Local Notation kp := (dkap e).
Hypothesis HR : lin3x17_row.rowRect e W x U K.
Lemma mass_valQ c v w : massG e W c v -> massG e W c w -> v=w.
Proof.
 destruct HR as (_ & _ & _ & Hl & _). unfold massG. intros A B. apply (vL_inj l kp v w ltac:(lia)). rewrite A,B. reflexivity.
Qed.
Lemma mass_reQ c v : massG e W c v -> massG e W (muL l*c) (reG l kp v).
Proof. unfold massG. intro A. rewrite vL_reG,A. ring. Qed.
Lemma mass_scQ c v : massG e W c v -> massG e W (l*c) (scG l kp v).
Proof. unfold massG. intro A. rewrite vL_scG,A. ring. Qed.
Theorem quarterQ u rs G :
 let x1:=x (S u) in let x2:=x (S (S u)) in let x3:=x (S (S (S u))) in let x4:=x (S (S (S (S u)))) in
 let rs1:=newL P x1 rs in let a:=lastPaid P x1 rs in
 let rs2:=removelast (newL P x2 rs1) in let b:=lastPaid P x2 rs1 in
 let rs3:=newL P x3 rs2 in let c:=lastPaid P x3 rs2 in
 let g:=train_cost P b c in let d:=lastPaid P x4 rs3 in
 let rs4:=removelast (newL P x4 rs3) in let G4:=(Z.to_N (token P d g)-2)%N in
 let xc:=last rs 0 in
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (S (S (S (S u)))<=U)%nat -> (length rs+2<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 (a=reG l kp xc /\ b=rbG l kp xc /\ c=rcG l kp xc /\ d=rdG l kp xc /\ last rs4 0=T4G l kp xc) /\
 (okG e a /\ okG e b /\ okG e c /\ okG e d) /\
 massG e W (cfL l u (length rs-1)) xc /\
 fullRoute e x4 rs3 g (save P G a b) /\
 readyGap e (rs3,sixGap P,Some g,Some (save P G a b)) /\
 readyGap e (rs4,G4,None,None) /\ rich P G4 /\
 ladderG e W (S (S (S (S u)))) 0 rs4 /\ length rs4=S (S (length rs)).
Proof.
 intros x1 x2 x3 x4 rs1 a rs2 b rs3 c g d rs4 G4 xc L Hn HU HK Ri G0.
 pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (L00:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 destruct (lin3ex6u_c_h42_rect.rect_place e W x U K u rs G None [] HR L ltac:(lia) ltac:(lia) ltac:(lia) G0) as (_ & G1 & L1 & N1 & Ma & Oka).
 fold x1 in G1,L1,N1,Ma,Oka. fold rs1 a in G1,L1,N1,Ma,Oka.
 destruct (lin3ex6u_c_h42_rect.rect_merge e W x U K (S u) rs1 (hold P G a) [] HR L1 ltac:(lia) ltac:(lia) ltac:(lia) G1) as (_ & G2 & L2 & N2 & Mb & Okb).
 fold x2 in G2,L2,N2,Mb,Okb. fold rs2 b in G2,L2,N2,Mb,Okb.
 destruct (lin3ex6u_c_h42_rect.rect_place e W x U K (S (S u)) rs2 (ownOf P b) (Some (keep P (hold P G a) b)) [] HR L2 ltac:(lia) ltac:(lia) ltac:(lia) G2)
   as (_ & G3 & L3 & N3 & Mc & Okc).
 fold x3 in G3,L3,N3,Mc,Okc. fold rs3 c in G3,L3,N3,Mc,Okc.
 rewrite <-(cost_hold P b c),<-(save_keep P G a b) in G3. fold g in G3.
 assert (Ba:0<=a<=dM e) by (destruct Oka as ((X1 & X2) & _);(clear - L00 X1 X2 a;lia)).
 assert (O1:cfL l (S (S u)) (length rs1)<=cfL l (S (S (S (S u)))) (length rs3)) by (apply cf_order;(clear - Hl Hn N1 N2 N3 rs1 rs2 rs3;lia)).
 destruct (lin3ex6u_c_h42_rect.rect_carry e W x U K (S (S (S u))) rs3 G a b c _ _ _ _ HR L3 ltac:(clear - Hn N1 N2 N3 rs1 rs2 rs3;lia) ltac:(clear - HU;lia) ltac:(clear - HK N1 N2 N3 rs1 rs2 rs3;lia) Ri Mb Mc
   ltac:(clear - Hn N1 rs1;lia) ltac:(clear - HU;lia) ltac:(clear - HK N1 rs1;lia) ltac:(clear - N2 rs1 rs2;lia) ltac:(clear - HU;lia) ltac:(clear - HK N1 N2 rs1 rs2;lia) Ba O1) as (Fu & _ & _ & _ & G4r & Ri4 & L4 & N4).
 fold x4 in Fu,G4r,Ri4,L4,N4. fold g d rs4 in Fu,G4r,Ri4,L4,N4. fold G4 in G4r,Ri4.
 assert (A4:massG e W (l^Z.of_nat (S (S (S (S u))))) x4) by exact (Hin (S (S (S (S u)))) ltac:(lia)).
 pose proof (paid_massG e W H4 Hl (S (S (S u))) P x4 rs3 ltac:(lia) A4 L3) as Md. fold d in Md.
 assert (Okd:okG e d) by (apply (Htest (S (S (S (S u)))) (length rs3) d ltac:(clear - Hl Hn N1 N2 N3 rs1 rs2 rs3;lia) ltac:(clear - HU;lia) ltac:(clear - HK Hl N1 N2 N3 rs1 rs2 rs3;lia) Md)).
 assert (Nr:rs<>[]) by (intro Z0;rewrite Z0 in Hn;cbn in Hn;lia).
 pose proof (ladder_lastG e W H4 u rs 0 Nr L) as Mx. fold xc in Mx. change (0+length rs-1)%nat with (length rs-1)%nat in Mx.
 assert (Ea:a=reG l kp xc).
 { apply (mass_valQ _ _ _ Ma). replace (length rs) with (S (length rs-1)) at 1 by (clear - Hl Hn;lia).
   rewrite cf_mu by (clear - Hl Hn;lia). exact (mass_reQ _ _ Mx). }
 assert (Eb:b=reG l kp a).
 { apply (mass_valQ _ _ _ Mb). rewrite N1,cf_mu by lia. exact (mass_reQ _ _ Ma). }
 assert (Ec:c=scG l kp b).
 { apply (mass_valQ _ _ _ Mc). rewrite N2,cf_lam by lia. exact (mass_scQ _ _ Mb). }
 assert (Ed:d=reG l kp c).
 { apply (mass_valQ _ _ _ Md). rewrite N3,N2,cf_mu by lia. rewrite N2 in Mc. exact (mass_reQ _ _ Mc). }
 assert (N4':length rs4=S (S (length rs))) by lia.
 assert (Nr4:rs4<>[]) by (intro Z0;rewrite Z0 in N4';cbn in N4';(clear - Hl Hn N4';lia)).
 pose proof (ladder_lastG e W H4 _ rs4 0 Nr4 L4) as My. rewrite N4' in My.
 assert (Ey:last rs4 0=scG l kp c).
 { apply (mass_valQ _ _ _ My). replace (0+S (S (length rs))-1)%nat with (S (length rs)) by (clear - Hl Hn;lia).
   rewrite cf_lam by lia. rewrite N2,N1 in Mc. exact (mass_scQ _ _ Mc). }
 split.
 { split;[exact Ea|]. split;[unfold rbG;rewrite <-Ea;exact Eb|].
   assert (Ec2:c=rcG l kp xc).
   { unfold rcG. rewrite <-Ea. apply (vL_inj l kp _ _ ltac:(lia)). rewrite Ec,Eb,vL_scG,!vL_reG,vL_scG.
     generalize (vL l kp a),(muL l). intros. ring. }
   split;[exact Ec2|]. split;[unfold rdG;rewrite <-Ec2;exact Ed|unfold T4G;rewrite <-Ec2;exact Ey]. }
 split;[exact (conj Oka (conj Okb (conj Okc Okd)))|].
 split;[exact Mx|]. split;[exact Fu|]. split;[exact G3|]. split;[exact G4r|]. split;[exact Ri4|]. split;[exact L4|exact N4'].
Qed.
Theorem sentQ u rs G :
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+8<=U)%nat -> (length rs+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 upMass e (cvR e x (S (S (S (S u)))) (crsR e x u rs G) (cGR e x u rs G))=factor P l*(cfL l u (length rs-1)*W) /\
 fullR e x u rs G /\ fullR e x (S (S (S (S u)))) (crsR e x u rs G) (cGR e x u rs G) /\
 ladderG e W (S (S (S (S u)))) 0 (crsR e x u rs G) /\ length (crsR e x u rs G)=S (S (length rs)) /\
 rich P (cGR e x u rs G) /\ readyGap e (crsR e x u rs G,cGR e x u rs G,None,None).
Proof.
 cbv beta iota zeta delta [qrowR crsR cGR cvR fullR].
 intros L Hn HU HK Ri G0.
 pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 assert (L00:0<=dlo e) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (quarterQ u rs G) as Q1. cbv zeta in Q1.
 destruct (Q1 L Hn ltac:(lia) ltac:(lia) Ri G0) as ((Ea & Eb & Ec & Ed & Ey) & (Oka & Okb & Okc & Okd) & Mx & Fu & _ & G4r & Ri4 & L4 & N4).
 clear Q1.
 set (xc:=last rs 0) in *.
 set (a:=lastPaid P (x (S u)) rs) in *. set (rs1:=newL P (x (S u)) rs) in *.
 set (b:=lastPaid P (x (S (S u))) rs1) in *. set (rs2:=removelast (newL P (x (S (S u))) rs1)) in *.
 set (c:=lastPaid P (x (S (S (S u)))) rs2) in *. set (rs3:=newL P (x (S (S (S u)))) rs2) in *.
 set (d:=lastPaid P (x (S (S (S (S u))))) rs3) in *. set (rs4:=removelast (newL P (x (S (S (S (S u))))) rs3)) in *.
 set (g:=train_cost P b c) in *. set (G4:=(Z.to_N (token P d g)-2)%N) in *.
 pose proof (quarterQ (S (S (S (S u)))) rs4 G4) as Q2. cbv zeta in Q2.
 destruct (Q2 L4 ltac:(clear - Hn N4 rs4;lia) ltac:(clear - HU;lia) ltac:(clear - HK N4 rs4;lia) Ri4 G4r) as ((Ea2 & Eb2 & Ec2 & Ed2 & _) & (Oka2 & Okb2 & Okc2 & Okd2) & _ & Fu2 & _).
 clear Q2.
 set (y:=last rs4 0) in *.
 set (a2:=lastPaid P (x (S (S (S (S (S u)))))) rs4) in *. set (ss1:=newL P (x (S (S (S (S (S u)))))) rs4) in *.
 set (b2:=lastPaid P (x (S (S (S (S (S (S u))))))) ss1) in *. set (ss2:=removelast (newL P (x (S (S (S (S (S (S u))))))) ss1)) in *.
 set (c2:=lastPaid P (x (S (S (S (S (S (S (S u)))))))) ss2) in *. set (ss3:=newL P (x (S (S (S (S (S (S (S u)))))))) ss2) in *.
 set (d2:=lastPaid P (x (S (S (S (S (S (S (S (S u))))))))) ss3) in *.
 split;[|exact (conj Fu (conj Fu2 (conj L4 (conj N4 (conj Ri4 G4r)))))].
 assert (T2:2<=token P d g) by (destruct Fu as (_ & _ & (_ & _ & X & _));exact X).
 assert (EG:Z.of_N G4=fromRow e xc-2).
 { unfold fromRow,trainAt. rewrite <-Eb,<-Ec,<-Ed. fold g. unfold G4. lia. }
 assert (EV:further P d2 (train_cost P b2 c2) (save P G4 a2 b2)=toRow e (nextCore e xc) G4).
 { unfold toRow,trainAt,nextCore. rewrite <-Ey,<-Ea2,<-Eb2,<-Ec2,<-Ed2. reflexivity. }
 assert (CR:cycleReady e xc G4).
 { split;[exact HD|]. split;[exact HA|].
   destruct Oka as ((A1 & A2) & _). destruct Okb as ((B1 & B2) & _). destruct Okc as ((C1 & C2) & _). destruct Okd as ((D1 & D2) & _).
   destruct Oka2 as ((A3 & A4) & _). destruct Okb2 as ((B3 & B4) & _). destruct Okc2 as ((C3 & C4) & _). destruct Okd2 as ((D3 & D4) & _).
   split;[|split].
   - unfold payable4. cbv zeta. rewrite <-Ea,<-Eb,<-Ec,<-Ed. lia.
   - unfold payable4,nextCore. cbv zeta. rewrite <-Ey,<-Ea2,<-Eb2,<-Ec2,<-Ed2. lia.
   - exact Ri4. }
 rewrite EV,(ordinary_mass e xc G4 CR EG). unfold projected. unfold massG in Mx. rewrite Mx. reflexivity.
Qed.
Theorem massQ m : forall u rs G,
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*m+8<=U)%nat -> (length rs+2*m+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 upMass e (xinR e x u rs G m)=lamNext l^Z.of_nat m*(factor P l*(cfL l u (length rs-1)*W)).
Proof.
 induction m as [|m IH];intros u rs G L Hn HU HK Ri G0.
 - unfold xinR. cbn [sttR]. rewrite (proj1 (sentQ u rs G L Hn ltac:(lia) ltac:(lia) Ri G0)).
   change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
 - rewrite xinR_S.
   destruct (sentQ u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as (_ & _ & _ & L4 & N4 & Ri4 & G4r).
   rewrite (IH _ _ _ L4 ltac:(lia) ltac:(lia) ltac:(lia) Ri4 G4r). rewrite N4.
   replace (S (S (length rs))-1)%nat with (S (S (length rs-1))) by lia.
   rewrite (cf_four l u (length rs-1) ltac:(lia)).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   generalize (lamNext l^Z.of_nat m),(cfL l u (length rs-1)),(factor P l),(lamNext l). intros p c f ln. ring.
Qed.
Theorem input_lawQ e' u rs G m :
 dlam e'=lamNext l -> dkap e'=kapLv l kp P ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+4*m+8<=U)%nat -> (length rs+2*m+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 massG e' (factor P l*(cfL l u (length rs-1)*W)) (dlam e'^Z.of_nat m) (xinR e x u rs G m).
Proof.
 intros El Ek L Hn HU HK Ri G0. unfold massG. rewrite El,Ek.
 exact (massQ m u rs G L Hn HU HK Ri G0).
Qed.
End RowRect.
End lin3h42_mass.

Module lin3h43_window.
Import Znumtheory Zpow_facts lin3e38_k2 lin3h30_ladder lin3e238_range lin3e554_factor lin3e40_l3 lin3e39_inst lin3e237_amount lin3e514_deficit
 lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3e41_fin lin3e252_formula lin3e252_range lin3e302_pure lin3e38_lvl
 lin3e252_amount lin3h32_band.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Import lin3h41_four.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Lemma third_roomL ka c u0 U : (9<=ka)%nat -> RL ka (4*U+24)%nat -> @massAt true ka c u0 -> 0<=u0 -> 0<c ->
 2^1100*lam3*c<=wt U -> tiny4 ka u0.
Proof.
 intros K H E U0 C0 CU. assert (K6:(6<=ka)%nat) by lia.
 pose proof (kap3_positive ka ltac:(lia)) as J.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U K6 H)) as [[_ Hi] _].
 pose proof (triple_factor ka (@lin3h20_admt.core0 true ka U) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 split;[exact U0|]. split;[exact J|].
 pose proof (m3_quarter ka) as Q4.
 unfold massAt in E. revert E T.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E T.
 assert (V1:kap3K ka<=vL lam3 (kap3K ka) u0) by (unfold vL;pose proof lam3_four;nia).
 assert (Y:0<=f*m).
 { replace (f*(c*m)) with (c*(f*m)) in E by ring. apply (proj1 (Z.mul_nonneg_cancel_l _ _ C0)). clear - E J V1;lia. }
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y CU) as A.
 replace (2^1100*lam3*c*(f*m)) with (2^1100*lam3*(f*(c*m))) in A by ring.
 replace (wt U*(f*m)) with (f*(wt U*m)) in A by ring. rewrite <-E,<-T in A. unfold vL in A at 2.
 exact (room4 _ _ _ _ _ J V1 A Hi Q4).
Qed.
Lemma top_massL ka U' : (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 let X:=budget4 ka (budget3 ka (@lin3h20_admt.core0 true ka U')) in
 vL (lamT 2) (kapT ka 2) X=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(wt U'*seed ka)) /\
 lin3e40_w4.lo4K ka<=X<=lin3e40_w4.M4K ka /\ 0<=factor (upperP ka) lam2*(wt U'*seed ka).
Proof.
 intros K H H9 X. assert (K6:(6<=ka)%nat) by lia. assert (K3:(3<=ka)%nat) by lia.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka U' K6 H)) as [[Lo _] Sg].
 pose proof (triple_factor ka (@lin3h20_admt.core0 true ka U') ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 assert (L3:0<=lo3K ka).
 { pose proof (lvg3_T ka K3) as (_ & _ & _ & L3 & _). exact L3. }
 assert (R9:2^1100*lam3*wt U'<=wt (U'+9)).
 { rewrite (wt_add U' 9). change (Z.of_nat 9) with 9.
   apply Z.mul_le_mono_nonneg_r;[pose proof (wt_pos U');lia|exact lam3_room]. }
 pose proof (third_roomL ka (wt U') _ (U'+9)%nat K H9 T ltac:(clear - L3 Lo;lia) (wt_pos U') R9) as T4.
 pose proof (fourth_range ka _ K3 T4) as [B _].
 pose proof (fourth_factor ka (budget3 ka (@lin3h20_admt.core0 true ka U')) K3) as F. cbv zeta in F.
 rewrite <-factor4L,T in F. rewrite T in Sg.
 split;[exact F|]. split;[exact B|exact Sg].
Qed.
Lemma four_smallL ka U' C B : (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat -> 0<=C -> 0<=B ->
 2^40*lamT 2^8*(B*C)<=wt U' ->
 2^39*(lamT 2^7*(C*(factor (upstairs ka) lam3*(factor (upperP ka) lam2*seed ka))))*B<=4^Z.of_nat (PL ka 3).
Proof.
 intros K H H9 C0 B0 Top.
 destruct (top_massL ka U' K H H9) as (MX & BX & _). cbv zeta in MX,BX.
 pose proof (lin3h36_four.unit_sign ka K) as Sg. pose proof (lam_low 2) as L.
 set (X:=budget4 ka _) in *. set (P:=PL ka 3) in *.
 assert (L00:0<=lin3e40_w4.lo4K ka).
 { pose proof (lin3e40_w4.lvg4_K ka ltac:(lia)) as (_ & _ & _ & X0 & _). exact X0. }
 assert (PA:1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);lia).
 assert (BM:4*X<=4^Z.of_nat P).
 { unfold lin3e40_w4.M4K in BX. fold P in BX.
   pose proof (Z.mul_div_le (4^Z.of_nat P-(12*Z.of_nat P+16)) 4 ltac:(clear;lia)). lia. }
 pose proof (lin3e311_kappa.next_constant ka 1 ltac:(lia) (lin3e311_kappa.next_constant ka 0 ltac:(lia) (lin3e550_scale.root_constant ka ltac:(lia)))) as KS.
 unfold lin3e305_room.row_scale in KS. change (PL ka 3) with P in KS.
 revert MX Sg KS. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka),(kapT ka 2). intros f1 f2 s k MX Sg KS.
 set (l:=lamT 2) in *.
 assert (A1:2^40*l^8*(B*C)*(f1*(f2*s))<=wt U'*(f1*(f2*s))) by (apply Z.mul_le_mono_nonneg_r;[exact Sg|exact Top]).
 assert (A2:2*(l*(2^39*(l^7*(C*(f1*(f2*s))))*B))=2^40*l^8*(B*C)*(f1*(f2*s))) by ring.
 assert (A3:vL l k X=wt U'*(f1*(f2*s))) by (rewrite MX;ring).
 assert (A4:vL l k X<=2*(l*4^Z.of_nat P)).
 { unfold vL. assert ((l-1)*X<=l*4^Z.of_nat P) by (apply Z.mul_le_mono_nonneg;(clear - BM BX L L00 P X l;lia)). lia. }
 apply (Z.mul_le_mono_pos_l _ _ l);lia.
Qed.
End lin3h43_window.

Module lin3h42_nine.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3e288_reserve lin3e39_inst lin3e271_full lin3e20_zone lin3e237_amount lin3e514_deficit
 lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h20_admt lin3h22_values lin3e41_fin lin3e538_tests lin3e236_deposit
 lin3e302_pure lin3e38_lvl lin3e42_fast lin3e252_amount lin3h32_line lin3e229_hit lin3e580_sound lin3e267_law lin3e270_range lin3h41_mass lin3h36_four
 lin3e549_weight.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Lemma cf_up l U k : 4<=l -> (S k<=U)%nat -> cfL l U k<=cfL l U (S k).
Proof.
 intros L H. destruct U as [|u];[lia|]. rewrite (cf_mu l u k),(cf_lam l u k) by lia.
 pose proof (cf_pos l u k L). unfold muL. nia.
Qed.
Lemma cf_rect l u k U K : 4<=l -> (k<=u)%nat -> (u<=U)%nat -> (k<=K)%nat -> (K<=U)%nat -> cfL l u k<=cfL l U K.
Proof.
 intros L H1 H2 H3 H4. apply (Z.le_trans _ (cfL l U k));[apply cf_order;[exact L|lia|lia]|].
 replace K with (k+(K-k))%nat by lia. assert (H5:(k+(K-k)<=U)%nat) by lia. revert H5. generalize (K-k)%nat. intro d.
 induction d as [|d IH];intro H5.
 - replace (k+0)%nat with k by lia. lia.
 - apply (Z.le_trans _ _ _ (IH ltac:(lia))). replace (k+S d)%nat with (S (k+d)) by lia. apply cf_up;[exact L|lia].
Qed.
Import lin3h30_ladder.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Lemma born_floor e W x U K u rs G :
 let P:=dP e in
 lin3x17_row.rowRect e W x U K -> 0<=dkap e -> 1<=dlo e ->
 ladderG e W u 0 rs -> (1<=length rs /\ 3*length rs<=2*u+3)%nat -> (u+8<=U)%nat -> (length rs+4<=K)%nat -> rich P G -> readyGap e (rs,G,None,None) ->
 4^Z.of_nat P<=xinR e x u rs G 0.
Proof.
 intros P RG Y2 Lo1 L Hn HU HK Ri G0.
 pose proof RG as (HD & HA & H4 & Hl & HW & Hin & Htest & _).
 assert (Nr:rs<>[]) by (intro Z0;rewrite Z0 in Hn;cbn in Hn;lia).
 pose proof (ladder_lastG e W H4 u rs 0 Nr L) as Mx. change (0+length rs-1)%nat with (length rs-1)%nat in Mx.
 set (xc:=last rs 0) in *.
 destruct (Htest u (length rs-1)%nat xc ltac:(lia) ltac:(lia) ltac:(lia) Mx) as ((Lox & _) & _).
 assert (X1:1<=xc) by lia.
 unfold massG in Mx.
 pose proof (lin3h42_mass.massQ e W x U K RG 0 u rs G L Hn ltac:(lia) ltac:(lia) Ri G0) as M0.
 change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0. unfold upMass in M0.
 apply (lin3e415_floor.link_floor P (dlam e) (dkap e) xc _ HA ltac:(clear - Hl;lia));[unfold vL;(clear - Hl X1 xc;nia)|unfold vL;(clear - Hl Lo1 Lox X1 Y2 xc;nia)|].
 rewrite Mx. exact M0.
Qed.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Lemma third_okL ka w c c1 v v0 U' : (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 c1<=c -> c<=wt U' -> (lin3x34_cap.occThree c) ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seed ka)) ->
 vL (lamT 2) (kapT ka 2) v0=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c1*seed ka)) ->
 lin3e40_w4.lo4K ka<=v0 ->
 okG (e4 ka w) v.
Proof.
 intros K HU HU9 C01 CU Dv M M0 Lo. assert (K3:(3<=ka)%nat) by lia.
 destruct (lin3h43_window.top_massL ka U' K HU HU9) as (MX & BX & _). cbv zeta in MX,BX.
 pose proof (lin3h36_four.unit_sign ka K) as Sg. pose proof lam4_low as L4.
 assert (B:lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka).
 { revert M M0 MX Sg. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s M M0 MX Sg.
   assert (A0:v0<=v).
   { apply (vL_le (lamT 2) (kapT ka 2) v0 v c1 c (f1*(f2*s)) ltac:(lia) Sg);[rewrite M0;ring|rewrite M;ring|exact C01]. }
   assert (A1:v<=budget4 ka (budget3 ka (@lin3h20_admt.core0 true ka U'))).
   { apply (vL_le (lamT 2) (kapT ka 2) _ _ c (wt U') (f1*(f2*s)) ltac:(lia) Sg);[rewrite M;ring|rewrite MX;ring|exact CU]. }
   lia. }
 exact (lin3x34_cap.three_ok ka w c v ltac:(clear - K;lia) Dv M B).
Qed.
Theorem three_rect ka w c0 x U3 K3 U' : (9<=ka)%nat -> RL ka (4*U'+24)%nat -> RL ka (4*(U'+9)+24)%nat ->
 lin3ex6_open.openReady ka ->
 0<c0 -> (lin3x34_cap.deepUnit c0) -> (K3<=U3)%nat -> cfL (lamT 2) U3 K3*c0<=wt U' ->
 (forall u, (u<=U3)%nat ->
   vL (lamT 2) (kapT ka 2) (x u)=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(lamT 2^Z.of_nat u*c0*seed ka))) ->
 lin3e40_w4.lo4K ka<=x 0%nat ->
 lin3x17_row.rowRect (e4 ka w) (W4 ka c0) x U3 K3.
Proof.
 intros K HU HU9 Lf C0 D0 HK Top Hx Lo. assert (K3':(3<=ka)%nat) by lia. pose proof lam4_low as L4.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 assert (Ms:forall c v, massG (e4 ka w) (W4 ka c0) c v ->
   vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*c0*seed ka))).
 { intros c v M. unfold massG,W4 in M. cbn [dlam dkap e4 d4K] in M. rewrite M. apply alg4. }
 split;[exact (lin3e40_w4.lvg4_K ka K3')|]. split;[exact (regA_PL ka 3 K3')|]. split;[exact P4|]. split;[exact L4|].
 split.
 { unfold W4. pose proof (lin3h36_four.unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 split.
 { intros u Hu. unfold massG,W4. cbn [dlam dkap e4 d4K]. rewrite (Hx u Hu). symmetry. apply alg4. }
 split.
 { intros u k v Hk Hu Hkk M. apply Ms in M. cbn [dlam e4 d4K] in M.
   pose proof (Hx 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r in M0.
   pose proof (cf_pos (lamT 2) u k L4) as Cp. pose proof (cf_rect (lamT 2) u k U3 K3 L4 ltac:(lia) Hu Hkk HK) as Ch.
   apply (third_okL ka w (cfL (lamT 2) u k*c0) (1*c0) v (x 0%nat) U' K HU HU9);[nia| |exact (lin3x34_cap.occ_cf c0 u k D0 Hk)|exact M|exact M0|exact Lo].
   apply (Z.le_trans _ (cfL (lamT 2) U3 K3*c0));[|exact Top].
   apply Z.mul_le_mono_nonneg_r;[lia|exact Ch]. }
 intros u k b c d Hk Mb Mc Y0.
 apply Ms in Mb. apply Ms in Mc. cbn [dlam e4 d4K] in Mb,Mc.
 exact (lin3x34_cap.three_hit ka c0 u k b c d ltac:(clear - K;lia) D0 Hk Mb Mc Y0).
Qed.
End lin3h42_nine.

Module lin3h28_place.
Import lin3e9_unit lin3e41_tow lin3e34_tr lin3e227_upper lin3e230_cost lin3e38_sz lin3e42_fast lin3e20_zone lin3e213_train lin3e214_end lin3e216_room
 lin3e257_gate lin3e93_sweep lin3e503_direct lin3e274_fee lin3e274_gap lin3e525_tick lin3e537_cross lin3e299_loose.
Local Open Scope Z_scope.
Lemma loose_row P v :
 lin3e299_loose.loose P v=lin3e34_tr.lvOf P ([],sixGap P,Some (Z.to_N (v-tollL P)),None).
Proof. reflexivity. Qed.
Lemma birth_top d r rs g gf :
 let u:=lastPaid (dP d) r rs in
 budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,Some gf) ->
 merge_test (dP d) (dD0 d) u -> lin3e257_gate.enough d u g gf ->
 tollL (Pnx (dP d))<=further (dP d) u g gf ->
 0<=further (dP d) u g gf ->
 Rise (dP d) r [lin3e34_tr.lvOf (dP d) (rs,sixGap (dP d),Some g,Some gf)]
  [lin3e34_tr.lvOf (dP d) (afterCarry (dP d) r rs g);lin3e299_loose.loose (Pnx (dP d)) (further (dP d) u g gf)].
Proof.
 intros u B R M E T Z0.
 refine (RiseCarry d r rs g gf [] _ B R M E _).
 apply RiseTop;[unfold Pnx;lia|exact Z0|fold u;lia].
Qed.
Lemma ready_long w g :
 (4100<=g)%N -> lin3e34_tr.MRof (dP w) (dM w)+4<=Z.of_N g ->
 readyGap w ([],sixGap (dP w),Some g,None).
Proof. intros A B. unfold readyGap,lin3e34_tr.GI. repeat split;[exact A|exact B]. Qed.
Lemma loose_merge w x v :
 let g:=Z.to_N (v-tollL (dP w)) in
 loneAdmission w x -> (4100<=g)%N -> lin3e34_tr.MRof (dP w) (dM w)+4<=Z.of_N g ->
 Rise (dP w) x [lin3e299_loose.loose (dP w) v] [lin3e34_tr.lvOf (dP w) (lin3e41_cyc.mgS (dP w) x [] g)].
Proof.
 intros g (B & M) A L. rewrite loose_row.
 exact (RiseMerge w x [] g [] B (ready_long w g A L) M).
Qed.
Lemma long_ready P M t b :
 RegA P -> 4*M<=4^Z.of_nat P -> (P+P+7<=t)%nat -> p4 t<=3*b ->
 lin3e34_tr.MRof P M+4<=b /\ 4100<=b.
Proof.
 intros D H L B.
 pose proof (cost_merge _ _ D H) as Mg.
 assert (K:0<=KR P+tollL P).
 { unfold tollL. rewrite (KR_R P (proj1 D)),(UK_R P (proj1 D)).
   pose proof (L_A P (proj1 D)). pose proof (n_A P (proj1 D)).
   pose proof (A_big P (proj1 D)). lia. }
 pose proof (compare_p4 _ _ L) as C. rewrite !p4plus in C. change (p4 7) with 16384 in C.
 pose proof (four_pos P). assert (1<=p4 P*p4 P) by nia. lia.
Qed.
Lemma row_exit_gap P t x b :
 RegA P -> 0<=x -> 4*x<=4^Z.of_nat P ->
 (P+P+7<=t /\ t+3<=Pnx P)%nat ->
 p4 t<=3*Z.of_nat b -> Z.of_nat b<=96*p4 t ->
 0<thirdGap P (savedGap P x b) /\ 2*thirdGap P (savedGap P x b)<p4 (S (Pnx P)).
Proof.
 intros R X0 X [L U] B A.
 pose proof (saved_margin P t b x R X L B).
 pose proof (four_pos t).
 pose proof (lin3e274_fee.exact_gap _ x b R ltac:(lia)).
 pose proof (overhead_pos _ _ R X0).
 pose proof (compare_p4 _ _ U) as D. rewrite p4plus in D. change (p4 3) with 64 in D.
 rewrite fourS. lia.
Qed.
End lin3h28_place.

Module lin3h69_last.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e41_cyc lin3e41_tow lin3e20_zone lin3e213_train lin3e288_reserve lin3e525_tick
 lin3e537_cross lin3h40_route.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma pl_form C y1 y2 (sv:N) :
 lin3e41_cyc.plS C y2 [] (lin3e41_cyc.ownS C y1 []) (Some sv)=
 ([y2],lin3e525_tick.sixGap C,Some (lin3e271_full.train_cost C y1 y2),Some sv).
Proof. reflexivity. Qed.
Lemma saved_form C y1 (g:N) : lin3e41_cyc.gBS C y1 [] g=lin3e274_gap.savedGap C y1 (N.to_nat g).
Proof. unfold lin3e41_cyc.gBS,lin3e274_gap.savedGap. rewrite N_nat_Z. reflexivity. Qed.
Lemma route_swap d r rs g gf gf' : lin3h40_route.fullRoute d r rs g gf -> 0<=lin3e230_cost.thirdGap (dP d) gf' ->
 lin3h40_route.fullRoute d r rs g gf'.
Proof.
 intros (S0 & H & (Ro & _ & T1 & T2)) Th. exact (conj S0 (conj H (conj Ro (conj Th (conj T1 T2))))).
Qed.
Import lin3e221_loop lin3e34_tr lin3e41_fin lin3e213_train lin3h36_four lin3h51_adm.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation P5 := (Pnx (Pnx up9)).
Theorem last_placed e W (x:nat->Z) (t:nat) (gg:N) :
 let P:=dP e in
 lin3x17_row.rowRect e W x 2 1 -> (5<=P)%nat -> lin3e537_cross.loneAdmission e (x 0%nat) ->
 (P+P+7<=t /\ t+3<=Pnx P)%nat -> p4 t<=3*Z.of_N gg -> Z.of_N gg<=96*p4 t ->
 lin3h40_route.carriesR e [] (lin3e41_cyc.plS P (x 1%nat) [] (lin3e41_cyc.ownS P (x 0%nat) [])
   (Some (lin3e41_cyc.gBS P (x 0%nat) [] gg))) [] (x 2%nat).
Proof.
 intros P R P5 LA Wn Lo Hi.
 pose proof R as (HD & HR & H4 & Hl & HW & Hin & Htest & Hcert).
 destruct (lin3e537_cross.lone_range e _ LA) as (Rg & X0 & X4). fold P in X4.
 set (G:=Z.to_N (4096*(p4 P*p4 P))).
 assert (Ri:lin3e288_reserve.rich P G).
 { unfold lin3e288_reserve.rich,G. pose proof (lin3e213_train.four_pos P). rewrite Z2N.id by nia. lia. }
 pose proof (Hin 0%nat ltac:(lia)) as M0. pose proof (Hin 1%nat ltac:(lia)) as M1.
 rewrite <-(lin3h32_line.cf_zero (dlam e) 0) in M0. rewrite <-(lin3h32_line.cf_zero (dlam e) 1) in M1.
 destruct (lin3ex6u_c_h42_rect.rect_carry e W x 2 1 1 [x 1%nat] G 0 (x 0%nat) (x 1%nat) 0 0 1 0 R
   (conj M1 I) ltac:(cbn;(clear;lia)) ltac:(clear;lia) ltac:(cbn;(clear;lia)) Ri M0 M1 ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia) ltac:(clear;lia)
   ltac:(clear - Rg X0;lia) (lin3h32_line.cf_order (dlam e) 0 0 2 1 Hl ltac:(clear;lia) ltac:(clear;lia))) as (Fu & _ & Hit & _).
 fold P in Fu,Hit.
 destruct (lin3h28_place.row_exit_gap P t (x 0%nat) (N.to_nat gg) HR X0 X4 Wn ltac:(rewrite N_nat_Z;exact Lo)
   ltac:(rewrite N_nat_Z;exact Hi)) as (Th & Sh).
 rewrite pl_form,saved_form.
 apply (lin3h40_route.carriesR_last e).
 - exact (route_swap _ _ _ _ _ _ Fu (Z.lt_le_incl _ _ Th)).
 - exact P5.
 - exact (conj Hit Sh).
Qed.
End lin3h69_last.
