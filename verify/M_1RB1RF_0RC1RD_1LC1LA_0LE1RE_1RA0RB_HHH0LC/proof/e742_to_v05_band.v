(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d26_to_e65_const e101_to_e121_lev e110_to_h08_path e116_to_e208_marker e12_to_e17_bval e138_to_e758_atom e17_to_f74_low
 e184_to_e227_upper e197_to_e213_contact e206_to_e742_upper e20_to_ex5_tie e239_to_e506_start e259_to_i38_budget e25_to_e74_c0 e30_to_e40_chk
 e343_to_e695_law e409_to_h50_bridge e450_to_xi2_site e457_to_i08_pass e472_to_e741_even e477_to_f03_head e56_to_e57_ev e585_to_e684_depth
 e601_to_zh2_arm e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e67_to_e72_word e687_to_x04_spent e72_to_e74_stk e72_to_e76_stop e74_to_e84_seq
 e77_to_perf_ta e82_to_e456_cap e93_to_e612_life.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e742_ceiling.
Lemma power_cap p q t a j :
 0<=p -> 0<=q -> 0<=t -> 0<=a<=j ->
 4*p+12<=j -> 2*q<=j -> 2*t+2<=j ->
 5*(4^(2*p+6))^2+16*4^q+178*a+53+20*4^t+7936*16^q+6*q+20+3*4^(2*t+2)<=4^(j+10).
Proof.
 intros. assert (V:forall z,z<=j -> 4^z<=4^j) by (intros;apply Z.pow_le_mono_r;lia).
 assert (B:j<4^j) by (apply Z.pow_gt_lin_r;lia).
 rewrite <-Z.pow_mul_r by lia. replace (16^q) with (4^(2*q)) by (rewrite Z.pow_mul_r by lia;reflexivity).
 rewrite (Z.pow_add_r 4 j) by lia. change (4^10) with 1048576.
 pose proof (V ((2*p+6)*2) ltac:(lia)). pose proof (V q ltac:(lia)). pose proof (V t ltac:(lia)).
 pose proof (V (2*q) ltac:(lia)). pose proof (V (2*t+2) ltac:(lia)). lia.
Qed.
End lin3e742_ceiling.

Module lin3e742_level.
Import lin3e69_seq lin3e56_memo lin3e72_ind lin3e84_seq lin3e72_join lin3e206_toll lin3e35_kap lin3e472_cost lin3e742_upper lin3e742_ceiling
 lin3e472_room lin3e212_short lin3e93_sweep.
Local Opaque P0K p4 seqL lp credit lin3e65_const.aL.
Lemma credit_limit m j :
 4*Z.of_nat (lp (seqL m))+12<=j -> 2*Z.of_nat (lp (seqL (S m)))<=j ->
 2*Z.of_nat (P0K (S (S m)+2))+2<=j -> credit m<=4^(j+10).
Proof.
 intros L Q T. refine (Z.le_trans _ _ _ (all_credit m) _).
 destruct (memo_seq_closed (S m)) as (_ & HN & HL & _).
 pose proof (lev_pa (S (S m)) _ ltac:(lia) HN HL).
 pose proof (lev_am (S (S m)) _ ltac:(lia) HN HL).
 unfold ceiling. apply power_cap;lia.
Qed.
Lemma eighth_scale : Z.of_nat (P0K 8)=502439.
Proof.
 rewrite (lin3e212_short.next_scale 7 ltac:(lia)). pose proof seven_level. lia.
Qed.
Lemma eighth_top : Z.of_nat (lp (seqL 4))=62802.
Proof.
 rewrite (lp_S 3),perf04_lp.lp4_eq. rewrite Nat2Z.inj_add,Nat2Z.inj_mul. reflexivity.
Qed.
End lin3e742_level.

Module lin3i18_meter.
Import lin3k_phi lin3e16_child lin3e17_val lin3e65_const lin3e56_memo lin3e67_step lin3e70_step lin3e72_run lin3e72_ind lin3e76_stop lin3e106_ev
 lin3e106_link lin3e107_cfold lin3e140_gap lin3e72_join lin3e196_num.
Lemma small_counter (F Q p z a L V T : Z) :
  21 <= a -> p = 46*a+12 -> 15*p <= L -> 3*L+1 <= Q -> F = 4096*Q ->
  z <= 0 -> 0 <= V -> V <= 30736*Q ->
  15*T = 22*F^2 - 120*(2*p+4+3)*(F+1) - 127 - 30*F*(80*a+28-8*p-30)
        + 5*(3*(64*z+416*L+8888*a+2714) + 3*(V-80*a-26) + 2*F+60*p+238)+90 ->
  T + 1000*a + 1000 <= 2*F^2.
Proof.
  intros A P L1 L2 EF Z0 V0 V1 ET.
  assert (B : 30*F*(8*p+2-80*a) <= 30*F*Q) by (apply Z.mul_le_mono_nonneg_l; lia).
  replace (30*F*Q) with (30*(F*Q)) in B by ring.
  assert (C : 0 <= 120*(2*p+4+3)*(F+1)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (D : 4096*F <= F*F) by (apply Z.mul_le_mono_nonneg_r; lia).
  assert (E : F*Q*4096 = F*F) by (rewrite EF; ring).
  replace (F^2) with (F*F) in * by ring.
  replace (30*F*(80*a+28-8*p-30)) with (-(30*F*(8*p+2-80*a))) in ET by ring.
  set (x := 30*F*(8*p+2-80*a)) in *. set (y := 120*(2*p+4+3)*(F+1)) in *.
  set (ff := F*F) in *. set (fq := F*Q) in *. clearbody x y ff fq. lia.
Qed.
Theorem landing_upper m b : Nat.odd m = true -> landing m b <= 3 * scale m ^ 2.
Proof.
  intro Ho. assert (E : Nat.even m = false) by (unfold Nat.odd in Ho; now apply negb_true_iff).
  destruct (n_ev m Ho) as [Hm He].
  pose proof (memo_seq_closed m) as HR. pose proof HR as (_ & HN & HL & _).
  pose proof (FbStop_real m b E) as HF.
  pose proof (tA_even (S m) (seqL m) Hm He HR _ HF) as ET.
  destruct (factsE (S m) (seqL m) Hm He HN HL) as (P & A & L & L1 & Z0 & Z1 & V & V1 & Q0 & Q1 & FQ & _).
  fold (scale m) in FQ, ET.
  replace (Z.of_nat (2 * lp (seqL m) + 4)) with (2 * Z.of_nat (lp (seqL m)) + 4) in ET by lia.
  assert (UB : tAzE (seqL m) + 1000 * aL (S m) + 1000 <= 2 * scale m ^ 2).
  { eapply small_counter; [exact A|exact P|exact L|exact Q0|exact FQ| | |exact V1|exact ET]; lia. }
  pose proof (lin3e140_gap.a2L_lb m b) as LB.
  unfold landing. rewrite scale_square, (tAS_oddm m E).
  assert (AM : aL (S (S m)) = 4 * aL (S m) + 1) by (unfold aL; cbn [Lp]; lia).
  assert (SQ : 0 <= scale m ^ 2) by (apply Z.pow_even_nonneg; exists 1%Z; reflexivity).
  unfold eAz. rewrite AM. lia.
Qed.
Lemma train_length q : Z.of_nat (lin3e107_cfold.tlenN (lin3e17_val.dtsN q)) <= 4 * 4 ^ Z.of_nat q - 4.
Proof.
  induction q as [|q IH]; [cbn; lia|].
  rewrite lin3e116_abs.dtsN_S. cbn [lin3e107_cfold.tlenN].
  rewrite lin3e0_fastphi.LpF_eq. pose proof (lin3e17_law.LpN_Z q) as L.
  rewrite !Nat2Z.inj_succ, !Z.pow_succ_r in * by lia.
  pose proof (Z.pow_pos_nonneg 4 (Z.of_nat q) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma trv_upper p I : lin3e116_abs.trv p I <= 4 ^ Z.of_nat p * (I + 2).
Proof.
  pose proof (lin3e116_abs.trv_closed p I) as C.
  pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)).
  set (x := 4 ^ Z.of_nat p * I) in *.
  replace (15 * 4 ^ Z.of_nat p * I) with (15 * x) in C by (unfold x; ring).
  replace (4 ^ Z.of_nat p * (I + 2)) with (x + 2 * 4 ^ Z.of_nat p) by (unfold x; ring).
  clearbody x. lia.
Qed.
Theorem start_parts m b : Nat.odd m = true ->
  lin3i08_pass.startMeter m b <= 48 * scale m ^ 3 + 37 * scale m.
Proof.
  intro Ho.
  destruct (a2_even_bound m b Ho) as [A2 _].
  destruct (lin3e196_num.landing_bound m b Ho) as (S100 & _ & _).
  pose proof (landing_upper m b Ho) as LU.
  pose proof (lin3e196_room.train_room m b) as GR.
  pose proof (lin3e758_cash.cash_pos (lin3e196_train.sweptC m b)) as CP.
  pose proof (train_length (S (S (lin3e196_train.shortP m)))) as TL.
  pose proof (trv_upper (S (lin3e196_train.shortP m))
    (lin3e116_abs.I1of (landing m b) (lin3e196_train.shortP m))) as TU.
  assert (F16 : scale m = 16 * 4 ^ Z.of_nat (S (lin3e196_train.shortP m))).
  { unfold scale, FF, lin3e196_train.shortP.
    replace (Z.of_nat (2 * lp (seqL m) + 4 + 2)) with (2 + Z.of_nat (S (2 * lp (seqL m) + 3))) by (clear;lia).
    rewrite Z.pow_add_r by lia. reflexivity. }
  assert (F4 : 4 ^ Z.of_nat (S (S (lin3e196_train.shortP m))) = 4 * 4 ^ Z.of_nat (S (lin3e196_train.shortP m))).
  { rewrite (Nat2Z.inj_succ (S _)), Z.pow_succ_r by lia. reflexivity. }
  assert (AP : 0 <= aL (S (S m))) by (unfold aL; lia).
  unfold lin3i08_pass.startMeter, lin3e196_train.budget, lin3e196_train.dead, lin3e758_cash.delta,
    lin3e196_train.sweptC, lin3e196_train.sweptI, eAz.
  cbn [snd lin3e107_cfold.olen1].
  unfold lin3e116_abs.I1of in *. rewrite F4 in *.
  set (u := 4 ^ Z.of_nat (S (lin3e196_train.shortP m))) in *.
  set (F := scale m) in *.
  assert (UP : 0 < u) by (unfold u; apply Z.pow_pos_nonneg; lia).
  set (I := 4 * landing m b + 4 - (2 * (4 * u) - 2)) in *.
  assert (IB : I + 2 <= 12 * F ^ 2) by (unfold I; lia).
  pose proof (Z.mul_le_mono_nonneg_l _ _ u ltac:(lia) IB) as M.
  replace (u * (12 * F ^ 2)) with (12 * (u * F ^ 2)) in M by ring.
  assert (F3 : 16 * (u * F ^ 2) = F ^ 3) by (rewrite F16; ring).
  set (t := lin3e116_abs.trv _ I) in *. set (w := u * (I + 2)) in *. set (v := u * F ^ 2) in *.
  set (c := lin3e758_cash.cash _) in *. set (g := lin3e140_gap.gd2L m b) in *.
  set (n := lin3e107_cfold.tlenN _) in *. set (f3 := F ^ 3) in *.
  rewrite Nat2Z.inj_add, Nat2Z.inj_add, N_nat_Z, Z2N.id by (unfold g; (clear - F F16 F4 GR S100 g u;lia)). change (Z.of_nat 14) with 14.
  clearbody t w v c g n f3 I u. clear - A2 S100 TL TU M F3 CP GR F16 UP AP. lia.
Qed.
Theorem start_cap m b : Nat.odd m = true ->
  lin3i08_pass.startMeter m b <= 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21).
Proof.
  intro Ho. refine (Z.le_trans _ _ _ (start_parts m b Ho) _).
  destruct (lin3e196_num.landing_bound m b Ho) as (S100 & _ & _).
  assert (E : 4 ^ (6 * Z.of_nat (lp (seqL m)) + 21) = 64 * scale m ^ 3).
  { unfold scale, FF. rewrite <- Z.pow_mul_r by lia. change 64 with (4 ^ 3). rewrite <- Z.pow_add_r by lia.
    f_equal. lia. }
  rewrite E. assert (P : 0 <= Z.of_nat (sizeC m)) by lia.
  set (F := scale m) in *. clearbody F.
  assert (X : 37 * F <= F * F * F) by nia.
  replace (F ^ 3) with (F * F * F) by ring. lia.
Qed.
End lin3i18_meter.

Module lin3i18_cap.
Import lin3e35_kap lin3e56_memo lin3e72_ind lin3e84_seq lin3e93_sweep.
Local Opaque lin3e72_ind.seqL lin3e56_memo.lp lin3e35_kap.P0K.
Lemma scale_rel m : (4 <= m)%nat -> (lp (seqL m) <= lin3e35_kap.P0K (m + 4))%nat.
Proof.
  intro H. induction H as [|m H IH].
  - pose proof lin3e742_level.eighth_top. pose proof lin3e742_level.eighth_scale. change (4 + 4)%nat with 8%nat. lia.
  - rewrite (lin3e84_seq.lp_S m). change (S m + 4)%nat with (S (m + 4)).
    rewrite (lin3e212_short.next_scale (m + 4) ltac:(lia)). lia.
Qed.
Lemma line_low k i : (lin3e35_kap.PK k <= lin3e38_lvl.PL k i)%nat.
Proof. induction i as [|i IH]; [apply le_n|]. cbn [lin3e38_lvl.PL]. unfold lin3e20_zone.Pnx. lia. Qed.
Lemma alt_low k z : (13 * lin3e35_kap.P0K k + 17 + z <= lin3e584_plan.altitude k z)%nat.
Proof.
  pose proof (lin3e684_depth.altitude_line k z) as A. change (4 + z)%nat with (S (3 + z)) in A.
  cbn [lin3e38_lvl.PL] in A. pose proof (line_low k (3 + z)) as B.
  unfold lin3e20_zone.Pnx in A. unfold lin3e35_kap.PK in B. lia.
Qed.
Lemma limit_low k z early : (lin3e584_plan.altitude k z <= lin3e769_width.upperLimit k z early)%nat.
Proof.
  destruct (lin3e687_plan.touch_prices k z) as [A B]. unfold lin3e769_width.upperLimit. destruct early; lia.
Qed.
Theorem start_cap_level m b i early : (4 <= m)%nat -> Nat.odd m = true ->
  lin3i08_pass.startMeter m b <=
  lin3e93_sweep.p4 (lin3e769_width.upperLimit (lin3e221_loop.level m) i early - 7).
Proof.
  intros H Ho. refine (Z.le_trans _ _ _ (lin3i18_meter.start_cap m b Ho) _).
  rewrite lin3e93_sweep.p4_eq. apply Z.pow_le_mono_r; [lia|].
  pose proof (scale_rel m H) as S1. pose proof (alt_low (lin3e221_loop.level m) i) as A.
  pose proof (limit_low (lin3e221_loop.level m) i early) as L.
  pose proof (lin3e681_scale.scale_large (lin3e221_loop.level m) ltac:(unfold lin3e221_loop.level; lia)) as G.
  replace (lin3e221_loop.level m) with (m + 4)%nat in * by (unfold lin3e221_loop.level; lia).
  revert S1 A L G. generalize (lin3e35_kap.P0K (m + 4)) (lp (seqL m)) (lin3e584_plan.altitude (m + 4) i)
    (lin3e769_width.upperLimit (m + 4) i early). intros. lia.
Qed.
End lin3i18_cap.

Module lin3v05_band.
Import lin3e41_tow lin3e20_zone lin3e35_kap.
Local Open Scope nat_scope.
Local Notation altitude := lin3e584_plan.altitude.
Local Notation dbAt := lin3e687_row.dbAt.
Local Notation profile := lin3e584_row.profile.
Local Notation PL := lin3e38_lvl.PL.
Local Notation affordable := lin3e690_price.affordable.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e671_law.rootDate
 lin3e669_align.rootLen lin3e594_prefix.passGaps lin3e696_room.lastRoom lin3e716_iter.rearAfter lin3e716_seed.rootSeed lin3e223_place.upperP
 lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps lin3e786_switch.secondToll lin3f01_enter.trainRuns lin3f01_enter.olderRuns
 lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Lemma top_scale k z : dP (profile k (S z))=4*dP (profile k z)+8.
Proof. rewrite !lin3e684_depth.price_at. replace (4+S z) with (S (4+z)) by lia. cbn [PL]. unfold Pnx. reflexivity. Qed.
Lemma alt_closed k z : altitude k (S z)+3*P0K k=2*dP (profile k (S z))+z+2.
Proof. rewrite lin3e684_depth.price_at. pose proof (lin3e684_depth.altitude_line k (S z)). lia. Qed.
Lemma alt_here k z : altitude k z+3*P0K k=2*dP (profile k z)+z+1.
Proof. rewrite lin3e684_depth.price_at. exact (lin3e684_depth.altitude_line k z). Qed.
Lemma db_closed k z : dbAt k z+3*P0K k+2=dP (profile k (S z))+z.
Proof.
 destruct (lin3e687_plan.touch_prices k z) as [A B]. pose proof (alt_closed k z) as C. pose proof (top_scale k z) as D.
 revert A B C D. generalize (dbAt k z),(altitude k z),(altitude k (S z)),(dP (profile k z)),(dP (profile k (S z))),(P0K k).
 intros. lia.
Qed.
Lemma inner_closed k z (t:bool) u :
 affordable k z t u <-> (dbAt k z+(if t then 20 else 19)<=u /\ u+(if t then 5 else 4)<=altitude k (S z)).
Proof.
 unfold lin3e690_price.affordable,lin3e690_price.lowAt,lin3e690_price.highAt,lin3e618_range.sizeLimit.
 pose proof (lin3i18_cap.alt_low k (S z)) as A. revert A. generalize (altitude k (S z)),(dbAt k z),(P0K k).
 intros a d p A. destruct t;lia.
Qed.
Lemma pk_next k : 1<=k -> PK (S k)=4*PK k+16.
Proof. intro K. unfold PK. rewrite (lin3e212_short.next_scale k K). lia. Qed.
Lemma scale_up k i : 1<=k -> PL (S k) i=PL k (S i)+8*4^i.
Proof.
 intro K. induction i as [|i IH].
 - cbn [PL Nat.pow]. unfold Pnx. rewrite (pk_next k K). lia.
 - change (PL (S k) (S i)) with (Pnx (PL (S k) i)). rewrite IH. change (PL k (S (S i))) with (Pnx (PL k (S i))).
   unfold Pnx. rewrite Nat.pow_succ_r'. lia.
Qed.
Lemma p0_pow k : 1<=k -> 3*P0K k+11=23*4^k.
Proof.
 intro K. induction K as [|k K IH].
 - vm_compute. reflexivity.
 - rewrite (lin3e212_short.next_scale k K),Nat.pow_succ_r'. lia.
Qed.
Lemma pl_low k i : 4^i*PK k<=PL k i.
Proof.
 induction i as [|i IH];[cbn [PL Nat.pow];lia|].
 change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx. rewrite Nat.pow_succ_r'.
 rewrite <-Nat.mul_assoc. revert IH. generalize (4^i*PK k),(PL k i). intros. lia.
Qed.
Lemma pl_high k i : PL k i+3<=4^i*(PK k+3).
Proof.
 induction i as [|i IH];[cbn [PL Nat.pow];lia|].
 change (PL k (S i)) with (Pnx (PL k i)). unfold Pnx. rewrite Nat.pow_succ_r'.
 rewrite <-Nat.mul_assoc.
 revert IH. generalize (4^i*(PK k+3)),(PL k i). intros. lia.
Qed.
Lemma top_facts k z :
 k=z+7 ->
 let T:=dP (profile k (S z)) in let F:=4^(5+z) in
 368*F=3*P0K k+11 /\ 1024*(2*P0K k+2)<=T /\ F*(2*P0K k+2)<=T /\ T+3<=F*(2*P0K k+5) /\ z+7<=P0K k /\ 1024<=F /\
 P0K (S k)=4*P0K k+11 /\
 dP (profile (S k) z)=T+2*F /\
 dP (profile (S k) (S z))=4*T+8+8*F /\
 dP (profile (S k) (S (S z)))=16*T+40+32*F.
Proof.
 intros K T F. assert (K1:1<=k) by lia.
 pose proof (p0_pow k K1) as P. replace k with (2+(5+z)) in P at 2 by lia. rewrite Nat.pow_add_r in P.
 change (4^2) with 16 in P. fold F in P.
 assert (FL:1024<=F).
 { unfold F. rewrite Nat.pow_add_r. change (4^5) with 1024. pose proof (Nat.pow_nonzero 4 z ltac:(lia)).
   revert H. generalize (4^z). intros. lia. }
 pose proof (pl_low k (5+z)) as L. pose proof (pl_high k (5+z)) as Hh. fold F in L,Hh.
 assert (ET:T=PL k (5+z)).
 { unfold T. rewrite lin3e684_depth.price_at. reflexivity. }
 rewrite <-ET in L,Hh. unfold PK in L,Hh.
 assert (ZP:z+7<=P0K k).
 { assert (z<4^z) by (apply Nat.pow_gt_lin_r;lia). unfold F in P. rewrite Nat.pow_add_r in P. change (4^5) with 1024 in P.
   revert P H. generalize (4^z),(P0K k). intros. lia. }
 split;[lia|]. split.
 { revert L FL. generalize (2*P0K k+2). intros x L FL. apply Nat.le_trans with (F*x);[|exact L].
   apply Nat.mul_le_mono_r. exact FL. }
 split;[exact L|]. split;[replace (2*P0K k+5) with (2*P0K k+2+3) by lia;exact Hh|]. split;[exact ZP|]. split;[exact FL|].
 split;[exact (lin3e212_short.next_scale k K1)|].
 rewrite !lin3e684_depth.price_at.
 pose proof (scale_up k (4+z) K1) as S1. pose proof (scale_up k (4+S z) K1) as S2. pose proof (scale_up k (4+S (S z)) K1) as S3.
 replace (4+S z) with (5+z) in S2 by lia. replace (4+S (S z)) with (6+z) in S3 by lia.
 replace (4+S z) with (5+z) by lia. replace (4+S (S z)) with (6+z) by lia.
 change (S (5+z)) with (6+z) in S2. change (S (6+z)) with (7+z) in S3.
 assert (E6:PL k (6+z)=4*T+8) by (rewrite ET;change (6+z) with (S (5+z));cbn [PL];unfold Pnx;reflexivity).
 assert (E7:PL k (7+z)=16*T+40) by (change (7+z) with (S (6+z));cbn [PL];rewrite E6;unfold Pnx;lia).
 assert (P4:4*4^(4+z)=F) by (unfold F;change (5+z) with (S (4+z));rewrite Nat.pow_succ_r';reflexivity).
 assert (P6:4^(6+z)=4*F) by (unfold F;change (6+z) with (S (5+z));rewrite Nat.pow_succ_r';reflexivity).
 change (S (4+z)) with (5+z) in S1. rewrite <-ET in S1.
 rewrite S1,S2,S3,E6,E7,P6. fold F. split;[lia|]. split;lia.
Qed.
End lin3v05_band.
