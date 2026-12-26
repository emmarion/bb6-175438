(* lin3yb7_w_xz0_cell (stage lin3xz0): THE COLLISION CELL OF ANY PRICED ROW: date 0 mod 4, 399.9 X < 15 A <= 472 X.  The slot is read by the next register (lin3xx7_law.slotRead, front FV).
     lin3xy4_cell has this for the rows of pinch and fold (deck lin3xu0_row.rD, row rR, date rU).  Here deck, row value and date are variables: size, factor and shift of the deck are those of row j of level k
     (El, Ek, Ep), the row satisfies lin3xy4_cell.cellDate and its date less two is readyAt (Far).  Proofs follow lin3xy4_cell line by line.
     row_adic : the 2-adic value of every price of such a row, for any row value r (lin3xy4_adic.row_two_adic had r = rR k j).   No level cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy9_clock.
From L3 Require lin3xy4_cell lin3xy4_adic lin3xy4_rest lin3xy4_law lin3xy4_walk lin3xx7_law lin3xw8b_num lin3xw8b_read lin3xw8_pick lin3xw4_row lin3xu0_row lin3xu0_state lin3xy0_row lin3xw7_ready lin3xv6_link lin3xv6_kind lin3xw8_fold lin3xw2_fold lin3xv7_num lin3xv7_read lin3f23_bottom lin3ya8_z_xu3_core lin3xu3_core lin3b1_jump lin3e105_skel lin3e35_hcr lin3e42_fast lin3e722_place lin3e271_full lin3e772_index lin3e775_seed lin3e775_walk lin3e666_tail lin3e674_clock lin3e305_room lin3i12_fee lin3e83_law lin3e35_kap lin3e39_inst lin3e38_lvl lin3ex5_tie lin3xx0_root lin3e775_law lin3xx7_strip lin3xu0_walk lin3ya8_z_xu0_walk lin3xd7_spent lin3e111_marg lin3e554_source lin3e653_start lin3e671_law lin3v13_scan lin3xs6_z_v13_scan.
From L3 Require lin3e20_zone lin3e573_order lin3e716_iter lin3e725_tag lin3e766_roll lin3f27_link lin3h97_row lin3i42_link.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e714_train lin3xs6_z_e714_train lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e594_prefix lin3e716_iter lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3xs6_z_f10_guard lin3f27_link lin3xs6_z_f27_link lin3f27_fold lin3h97_scan lin3h97_link lin3xs6_z_h97_link lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3xs6_z_i03_scan lin3i44_tape lin3xs6_z_i44_tape.
From L3 Require Import lin3v11_tie lin3xs6_z_v11_tie lin3v11_tierows lin3xs6_z_v11_tierows lin3v13_link lin3xs6_z_v13_link lin3x92_scan lin3xs6_z_x92_scan.
From L3 Require lin3e331_unit.
From L3 Require lin3h24_two lin3e111_int lin3e767_fund lin3e768_prior lin3w01_ties lin3exi_bottom lin3e40_w4 lin3e38_sz lin3e9_unit lin3xv4_visit lin3xv4_read lin3ya8_z_xv4_read lin3ya8_z_xt2_read lin3xt2_even lin3e695_drop lin3e570_row lin3e729_caller lin3e722_price lin3e565_seed lin3e565_tail lin3e766_growth lin3e663_drift lin3e664_head lin3e675_zero lin3e716_rear lin3e108_end lin3xe5_cut lin3x11_guard lin3h78_wide lin3w11_rows lin3w12_rowg lin3f56_lean lin3i49_form lin3i41_prices lin3e735_fee lin3f27_link.
From L3 Require lin3xx7_strip lin3xx7_read lin3xd0_row lin3xt9_core lin3e664_solid lin3e544_head lin3e530_ledger lin3e566_stream lin3xw4_link lin3xw4_visit lin3xw4_num lin3xw4_read lin3xw4_res lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya8_z_xu3_core lin3xu3_back lin3e288_reserve lin3exk_root lin3xu3_num lin3e776_enough lin3e42_fast lin3e39_sz lin3h101_row lin3e724_tok lin3e722_gap lin3e768_prior lin3e767_fund lin3e570_slots lin3e566_core lin3e669_align lin3e525_tick lin3e594_prefix lin3e774_residue lin3e772_index lin3e271_full lin3e9_unit lin3e39_inst.
From L3 Require Import lin3ya8_z_xv4_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Transparent rearAfter savedCount.
Local Open Scope nat_scope.
Local Notation AP := lin3e9_unit.AP.
Theorem row_adic k j d r u i a V : (7<=k)%nat -> lin3e41_tow.LvD d -> dlam d=lin3e39_inst.lamT (S j) -> dkap d=lin3e39_inst.kapT k (S j) -> (i<=u)%nat -> (0<=V<=16*a)%Z -> (16*a<=lin3e83_law.pK k)%Z -> (V<=16*2^Z.of_nat (S j)*Z.of_nat (u-i))%Z ->
 (2^V | valueAt d r u i-lin3e39_inst.cT k (S j))%Z.
Proof.
 intros K D El Ek I (V0 & Va) Ra Vl. set (v:=valueAt d r u i).
 pose proof (lin3e573_order.mass_mark d r u i D I) as M. fold v in M. unfold lin3e573_order.capital,lin3e27_geo.vL in M. rewrite El,Ek in M. unfold lin3e555_order.gainAt in M.
 assert (Dv:(2^V | (lin3e39_inst.lamT (S j)-1)*v+lin3e39_inst.kapT k (S j))%Z).
 { rewrite M. apply Z.divide_mul_l,Z.divide_mul_r. destruct (lin3xy4_adic.lam_two (S j)) as (q & E). rewrite E,Z.pow_mul_l,<-Z.pow_mul_r by (try apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;lia).
   apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. lia. }
 assert (Dc:(2^V | lin3e39_inst.kapT k (S j)+(lin3e39_inst.lamT (S j)-1)*lin3e39_inst.cT k (S j))%Z) by (apply (Z.divide_trans _ (2^(16*a)));[apply lin3ex5_tie.pow2_div;lia|exact (lin3xy4_adic.fixed_all k a K ltac:(lia) Ra (S j))]).
 apply (Znumtheory.Gauss _ (lin3e39_inst.lamT (S j)-1));[|apply lin3xx0_root.odd_rel;[lia|apply lin3xy4_adic.lam_even]].
 revert Dv Dc. clear. generalize (lin3e39_inst.lamT (S j)) (lin3e39_inst.kapT k (S j)) (lin3e39_inst.cT k (S j)) v. intros l kp c w Dv Dc.
 replace ((l-1)*(w-c))%Z with (((l-1)*w+kp)-(kp+(l-1)*c))%Z by ring. apply Z.divide_sub_r;[exact Dv|exact Dc].
Qed.
Section Row.
Variables (k j:nat) (d:ldat) (r:Z) (u m:nat).
Hypothesis K : 7<=k.
Hypothesis J : j+4<=k.
Hypothesis El : dlam d=lin3e39_inst.lamT (S j).
Hypothesis Ek : dkap d=lin3e39_inst.kapT k (S j).
Hypothesis Ep : dP d=lin3e38_lvl.PL k (S (S j)).
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r u).
Local Notation X := (4^Z.of_nat (dP d))%Z.
Local Notation t := (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)).
Local Notation b := (lin3e570_row.rowPrice d r (S t)).
Local Notation c := (lin3e570_row.rowPrice d r (S (S t))).
Local Notation Cc := (lin3e39_inst.cT k (S j)).
Local Notation Ww := (lin3xy4_adic.Wd k (S j)).
Local Notation Kc := (5*lin3xy4_adic.Wd k (S j)-27*Z.of_nat (dP d)-42)%Z.
Hypothesis Ph : u=t+3.
Hypothesis H : lin3xy4_cell.cellDate d r u m (S j).
(* the two early dates of the slot are far from their marks *)
Hypothesis Far : lin3xy9_clock.readyAt k (S j) (u-2).
Let RA : lin3e42_fast.RegA P := proj1 H.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 H).
(* two powers: V = 16 (k + j + 6) *)
Local Notation a0 := (Z.of_nat k+Z.of_nat j+6)%Z.
Lemma room_pk : (16*a0<=lin3e83_law.pK k)%Z.
Proof.
 pose proof (lin3xy4_adic.size_at k 0 ltac:(lia)) as Pu. change (4^Z.of_nat 0)%Z with 1%Z in Pu. change (lin3e38_lvl.PL k 0) with (lin3e35_kap.PK k) in Pu.
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 assert (G:forall q,(50*(Z.of_nat q+7)<=4^(Z.of_nat q+7))%Z).
 { induction q as [|q IH];[vm_compute;discriminate|]. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat q)+7)%Z with (Z.succ (Z.of_nat q+7)) by lia. rewrite Z.pow_succ_r by lia. lia. }
 specialize (G (k-7)). replace (Z.of_nat (k-7)+7)%Z with (Z.of_nat k) in G by lia. lia.
Qed.
Lemma dates_far : (a0<=2^Z.of_nat (S j)*Z.of_nat (S t-S t/2))%Z /\ (a0<=2^Z.of_nat (S j)*Z.of_nat (S (S t)-S (S t)/2))%Z.
Proof.
 destruct Far as (s & A & B & _). assert (T1:(1<=2^Z.of_nat (S j))%Z) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S j)) ltac:(lia) ltac:(lia));lia).
 assert (E:(Z.of_nat (2^S j)=2^Z.of_nat (S j))%Z) by (rewrite Nat2Z.inj_pow;reflexivity). assert (Z1:(a0<=2^Z.of_nat (S j)*Z.of_nat s)%Z) by (rewrite <-E;clear - A;lia).
 assert (S1:s<=S t-S t/2 /\ s<=S (S t)-S (S t)/2).
 { pose proof Ph as Pu. assert (E4:exists w,t=2*w+1) by (exists (4+2*lin3e565_tail.thirdLength u);unfold lin3e565_seed.thirdDate;clear;lia). destruct E4 as (w & E4). rewrite E4 in Pu |- *. rewrite Pu in B. clear - B.
   replace (S (2*w+1)/2) with (S w) by (apply (Nat.div_unique _ _ _ 0);lia). replace (S (S (2*w+1))/2) with (S w) by (apply (Nat.div_unique _ _ _ 1);lia). lia. }
 split;(apply (Z.le_trans _ _ _ Z1);apply Z.mul_le_mono_nonneg_l;lia).
Qed.
Lemma price_adic : (2^(16*a0) | b-Cc)%Z /\ (2^(16*a0) | c-Cc)%Z.
Proof.
 pose proof dates_far as (D1 & D2). pose proof room_pk as R. pose proof (proj1 (proj1 Pl)) as Ld.
 assert (T1:(1<=2^Z.of_nat (S j))%Z) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S j)) ltac:(lia) ltac:(lia));lia).
 assert (G:forall w,(a0<=2^Z.of_nat (S j)*w)%Z -> (16*a0<=16*2^Z.of_nat (S j)*w)%Z) by (intros w Hw;rewrite <-Z.mul_assoc;lia).
 split;[refine (row_adic k j d r (S t) (S t/2) a0 (16*a0) K Ld El Ek _ _ R (G _ D1))|refine (row_adic k j d r (S (S t)) (S (S t)/2) a0 (16*a0) K Ld El Ek _ _ R (G _ D2))];try (apply Nat.Div0.div_le_upper_bound;lia);lia.
Qed.
Lemma early_at a : 1<=a<u -> lin3e722_price.earlyPrice P (lin3e570_row.rowPrice d r a).
Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E & _). exact (E a). Qed.
Lemma u_far : 12<=u. Proof. pose proof H as (_ & _ & _ & _ & _ & U & _). exact U. Qed.
Lemma cell_cone : (exists w,0<=w /\ Ww=3*w)%Z /\ (19*Z.of_nat P<=Ww)%Z /\ (Ww<=Z.of_nat P*Z.of_nat P)%Z /\ (1000<=Z.of_nat P)%Z.
Proof. rewrite Ep. exact (lin3xy4_adic.wd_cone k K (S j)). Qed.
Lemma thin_size : (12*lin3xw8b_num.thinF P+4*Kc+5000<2^(16*a0))%Z.
Proof.
 pose proof cell_cone as (_ & _ & W2 & P0). pose proof (lin3xy4_adic.size_top k (S (S j)) ltac:(lia)) as Tp. rewrite <-Ep in Tp. set (p:=Z.of_nat P) in *.
 assert (Lm:Z.of_nat (lin3e714_train.limit P)=((4*p+16)^2)%Z) by (unfold lin3e714_train.limit,p;rewrite Nat2Z.inj_pow;lia).
 unfold lin3xw8b_num.thinF. rewrite Lm.
 assert (Pp:(1000*p<=p*p)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). assert (S1:((4*p+16)^2+2<=17*p^2)%Z) by lia.
 assert (S2:(((4*p+16)^2+2)^4<=(17*p^2)^4)%Z) by (apply Z.pow_le_mono_l;split;[pose proof (Z.pow_nonneg (4*p+16) 2 ltac:(lia));lia|exact S1]).
 assert (E8:((17*p^2)^4=83521*p^8)%Z) by ring.
 assert (U8:(p*p<=p^8)%Z) by (replace (p^8)%Z with (p*p*p^6)%Z by ring;assert (1<=p^6)%Z by (change 1%Z with (1^6)%Z;apply Z.pow_le_mono_l;lia);rewrite <-(Z.mul_1_r (p*p)) at 1;apply Z.mul_le_mono_nonneg_l;lia).
 assert (P8:(p^8<=2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)))%Z).
 { clear - Tp P0. set (e:=(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)%Z) in *. assert (E0:(0<=e)%Z) by (unfold e;lia). clearbody e. rewrite (Z.mul_comm 8),(Z.pow_mul_r 2 e 8 E0 ltac:(discriminate)). apply Z.pow_le_mono_l. split;[clear - P0;lia|exact Tp]. }
 assert (Tw:(2^(16*a0)=2^32*2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)))%Z) by (clear;rewrite <-Z.pow_add_r by lia;f_equal;lia).
 assert (M8:(1000*1000<=p*p)%Z) by (clear - P0;apply Z.mul_le_mono_nonneg;lia).
 rewrite Tw. rewrite E8 in S2. revert S2 U8 P8 M8 W2. clear. change (2^32)%Z with 4294967296%Z.
 generalize (((4*p+16)^2+2)^4)%Z (p^8)%Z (2^(8*(2*(Z.of_nat k+Z.of_nat (S (S j)))+4)))%Z (p*p)%Z. intros e1 e2 e3 e4. subst p. pose proof (Nat2Z.is_nonneg P). intros. lia.
Qed.
Lemma Y0 : (0<=y)%Z. Proof. pose proof H as (_ & _ & _ & _ & _ & _ & _ & A & _). lia. Qed.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Lemma rest_at : (exists v,lin3xu2_core.cascade P 0 y=(nil,(P,P,lin3e775_seed.lowStart P y,v))) /\
 g1=(Z.of_N (lin3e271_full.train_cost P b c)-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))%Z /\ (0<g1)%Z.
Proof.
 pose proof u_far as U.  pose proof (proj1 (proj2 Pl)) as D4.
 assert (X0:(0<X)%Z) by (apply Z.pow_pos_nonneg;lia).
 exact (lin3xy4_rest.rest_form P y b c RA D4 (proj1 (early_at (S t) ltac:(lia))) (proj1 (early_at (S (S t)) ltac:(lia))) Y0 ltac:(lia) Hi).
Qed.
Lemma need_at : lin3xw8_pick.needR P=(8*Z.of_N (lin3b1_jump.LpN (2*P+2))-6*Z.of_nat P-4)%Z.
Proof.
 pose proof RA as (Rg & Ch & _).
 pose proof (lin3xu3_num.need_form P Rg Ch) as N. pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E.
 replace (Z.of_nat (S (2*P+2))) with (3+(Z.of_nat P+Z.of_nat P))%Z in E by lia. rewrite !Z.pow_add_r in E by lia. change (4^3)%Z with 64%Z in E.
 unfold lin3xw8_pick.needR. unfold lin3e774_residue.scale in N. lia.
Qed.
(* THE THIN SET HOLDS NO ROW *)
Theorem rest_thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof.
 pose proof rest_at as (_ & _ & Pos). pose proof cell_cone as ((w & W0 & Ew) & W1 & W2 & P0). pose proof price_adic as (Db & Dc). pose proof room_pk as R.
 assert (Pk:(lin3e35_kap.PK k<=P)%nat) by (rewrite Ep;change (lin3e38_lvl.PL k (S (S j))) with (Pnx (lin3e38_lvl.PL k (S j)));clear;induction j as [|i IH];[cbn;unfold Pnx;lia|change (lin3e38_lvl.PL k (S (S i))) with (Pnx (lin3e38_lvl.PL k (S i)));unfold Pnx in *;lia]).
 assert (PKz:Z.of_nat (lin3e35_kap.PK k)=(2*lin3e83_law.pK k+2)%Z) by (unfold lin3e35_kap.PK,lin3e83_law.pK;lia).
 pose proof (lin3xy4_adic.wd_fix k (16*a0) K ltac:(lia) ltac:(lia) (S j)) as Fx.
 assert (Dv:(2^(2*(8*a0)) | 3*g1+Kc)%Z).
 { replace (2*(8*a0))%Z with (16*a0)%Z by ring. unfold lin3xy4_rest.restForm.
   assert (Vx:(2^(16*a0) | X)%Z) by (rewrite lin3xx0_root.pow4_two by lia;apply lin3ex5_tie.pow2_div;lia).
   exact (lin3xy4_cell.rest_div _ _ _ _ _ _ _ _ Vx Db Dc Fx). }
 refine (lin3xy4_rest.thin7_none P Kc (8*a0) g1 ltac:(lia) _ ltac:(lia) ltac:(lia) Dv Pos need_at _).
 - exists (5*w-15*Z.of_nat P-21)%Z. lia.
 - replace (2*(8*a0))%Z with (16*a0)%Z by ring. exact thin_size.
Qed.
Local Notation fee := (lin3e271_full.train_cost P b c).
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Lemma cell_pick : lin3xw8b_num.room7 P (Z.to_N g1) 1 \/ lin3xw8b_num.rung_takes P (Z.to_N g1).
Proof.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (early_at (S t) ltac:(lia)) as Yb. pose proof (early_at (S (S t)) ltac:(lia)) as Zb.
 pose proof (lin3e724_tok.gold P _ _ RA D4 Yb Zb) as (_ & Fr). pose proof (lin3e722_place.good_fee P _ _ RA D4 Yb Zb) as (Fu & _). change (Z.to_N _) with fee in Fu. change (lin3e271_full.train_cost P _ _) with fee in Fr.
  pose proof (lin3xy4_cell.low_slot d r u m (S j) H) as Sl. pose proof (lin3xy4_cell.row_mod d r u m (S j) H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
 replace (P+(P-P)) with P in Cb,C4 by lia. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0. pose proof need_at as Ne.
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in D4. destruct D4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 destruct (lin3xw8b_num.pick7 P (Z.to_N g1) ltac:(lia) Ne) as [T|R].
 - intros _. rewrite Z2N.id by lia. destruct Md as (zz & Md). rewrite Eg. clear - Fr C4 Ne Md. lia.
 - rewrite Z2N.id by lia. lia.
 - exfalso. exact (rest_thin T).
 - exact R.
Qed.
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof.
 intros R0 R1. exists (4*P+13). split;[lia|]. split;[lia|]. intros q s Q1 Q2 Fr.
  destruct (lin3xy4_cell.slot_cell d r u m (S j) H Ph) as (js & gf & F & _ & Pb & Rb). unfold lin3xw4_visit.deepSlot. cbv zeta. rewrite F.
 pose proof rest_at as ((v & Ec) & Eg & Pos). pose proof u_far as U.  pose proof (proj1 (proj1 RA)) as Big. pose proof (proj1 (proj2 Pl)) as D4.
 pose proof (lin3xy4_cell.low_slot d r u m (S j) H) as Sl. pose proof (lin3xy4_cell.row_mod d r u m (S j) H) as X3.
 pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & Ld & (On & _) & H2 & J1 & J2 & W) & _).
 pose proof (lin3xx7_read.low_facts P (dh d) 0 y (proj1 RA) (proj1 (proj2 RA)) D4 X3 H2 J1 J2 W Y0 Ld Sl On) as Fa. rewrite Ec in Fa. destruct Fa as (_ & _ & _ & All & Tk & T0 & _).
 cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 assert (Gg:Z.to_N g1=Z.to_N (Z.of_N fee-4-lin3e775_walk.shortCost P P (lin3e775_seed.lowStart P y))) by (rewrite Eg;reflexivity).
 destruct cell_pick as [Rm|(w & Wh & CB & Eb)].
 - rewrite Gg in Rm.
   destruct (lin3xw8b_read.read_drop7 1 mg P (Z.to_N (v-2)) nil (2*P+2) _ _ 1 q s (le_n _) ltac:(lia) R0 R1 ltac:(constructor;[exact Hm|constructor]) Tk T0 eq_refl ltac:(cbn [length];lia) Rm Q1 Q2 Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
   pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm. assert (R:(1<=mg+1)%Z) by (unfold rOK in R1;lia).
   destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P 0 (q+2*P+6+1) e1 gf ltac:(lia) R ltac:(lia) D4 (proj1 (proj2 RA)) ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
   do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
   + replace (q+(4*P+13)) with (q+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (S (2*P+2)) by lia.
     cbn [List.app] in D1. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
 - rewrite Gg in CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
   destruct (lin3xw8b_read.read_coll7 1 mg P (Z.to_N (v-2)) (Z.to_N (lin3e775_walk.shortToken P P (lin3e775_seed.lowStart P y)-2)) _ gf w q s (le_n _) ltac:(lia) D4 (proj1 (proj2 RA)) R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Q1 Q2 Fr) as (o & l & e & S1 & Me & D1).
   exists o,l,e. split;[exact S1|]. split.
   + unfold lin3xs6_z_i42_link.stateG. cbn [fst snd lin3f27_link.fK lin3h97_link.sH]. replace (q+(4*P+13)) with (q+4*P+13) by lia. exact Me.
   + intro T. unfold lin3xu2_row.cascadeBack. rewrite Ec. unfold lin3xu2_row.dropped,lin3xu2_row.shortTape. cbn [List.app List.map]. replace (P+P+3) with (2*P+3) by lia. exact (D1 T).
Qed.
End Row.
