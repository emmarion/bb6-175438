(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 d31_to_e16_pi e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e131_to_f44_vnil
 e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e224_to_e483_uniform e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e305_to_e311_small
 e30_to_e40_chk e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e579_speed e38_to_e772_index e39_to_e365_tight e39_to_w08_pow
 e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e448_to_f23_slots e477_to_f03_head e491_to_e706_join e516_to_e715_compare e522_to_e566_weight
 e565_to_exv_law e648_to_x93_return e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_h22_four
 e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e724_to_f80_f23_bottom e725_space_to_space e732_to_v12_mid e734_to_x03_tape e735_to_xv5_poly
 e736_to_x05_slot e741_to_v11_wordall e74_to_e196_spill e764_to_xy4_read e772_to_xu8_three e774_to_xf2_cut e775_law_to_law e775_to_xu2_fall
 e83_to_e89_tokj e84_to_e714_step ex7_to_xu3_back exd_to_xx0_root exi_to_exk_root exk_to_xt9_core exv_to_exv_rows exv_to_xy0_read exv_to_yb1_paid
 f14_to_v16_word f17_to_h93_rows f56_to_xe5_cut h68_to_x12_v_i40_rows i03_to_v13_slot i03_to_zf0_contact i12_to_w12_guards i24_to_x05_three
 m1_to_m2_reent v18_to_xf4_cut w14_to_xf5_mark w27_to_xt0_tall w41_to_xt7_root x11_to_xv9_layers x11_to_xx1_num x48_to_xw8b_two xd0_to_zg_restnum
 xf1_to_xz3_deep xi2_to_xu0_walk xs7_to_xw4_visit xv4_to_ya4_high0 xv7_to_ya4_miss1 xv7_to_ya6_class xw2_to_xw2_room xy4_adic_to_rest xy4_to_xz4_num
 xy9_clock_to_clock xz1_saved_to_strip xz1_to_zg_row xz6_num_to_read.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation taggedGap := lin3e715_saved.taggedGap.

Module lin3xz0_cell.
(* The collision cell of any priced row: date 0 mod 4, 399.9 X < 15 A <= 472 X. The slot is read by the next register (lin3xx7_law.slotRead, front FV).
   lin3xy4_cell has this for the rows of pinch and fold (deck lin3xu0_row.rD, row rR, date rU). Here deck, row value and date are variables: size, factor
   and shift of the deck are those of row j of level k (El, Ek, Ep), the row satisfies lin3xy4_cell.cellDate and its date less two is readyAt (Far).
   row_adic : the 2-adic value of every price of such a row, for any row value r. *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Theorem row_adic k j d r u i a V : (6<=k)%nat -> lin3e41_tow.LvD d -> dlam d=lin3e39_inst.lamT (S j) -> dkap d=lin3e39_inst.kapT k (S j) -> (i<=u)%nat -> (0<=V<=16*a)%Z -> (16*a<=lin3e83_law.pK k)%Z -> (V<=16*2^Z.of_nat (S j)*Z.of_nat (u-i))%Z ->
 (2^V | valueAt d r u i-lin3e39_inst.cT k (S j))%Z.
Proof.
 intros K D El Ek I (V0 & Va) Ra Vl. set (v:=valueAt d r u i).
 pose proof (lin3e573_order.mass_mark d r u i D I) as M. fold v in M. unfold lin3e573_order.capital,lin3e27_geo.vL in M. rewrite El,Ek in M. unfold lin3e555_order.gainAt in M.
 assert (Dv:(2^V | (lin3e39_inst.lamT (S j)-1)*v+lin3e39_inst.kapT k (S j))%Z).
 { rewrite M. apply Z.divide_mul_l,Z.divide_mul_r. destruct (lin3xy4_adic.lam_two (S j)) as (q & E). rewrite E,Z.pow_mul_l,<-Z.pow_mul_r by (try apply Z.mul_nonneg_nonneg;try apply Z.pow_nonneg;(clear - V0 Vl;lia)).
   apply Z.divide_mul_r. apply lin3ex5_tie.pow2_div. clear - V0 Vl;lia. }
 assert (Dc:(2^V | lin3e39_inst.kapT k (S j)+(lin3e39_inst.lamT (S j)-1)*lin3e39_inst.cT k (S j))%Z) by (apply (Z.divide_trans _ (2^(16*a)));[apply lin3ex5_tie.pow2_div;lia|exact (lin3xy4_adic.fixed_all k a K ltac:(lia) Ra (S j))]).
 apply (Znumtheory.Gauss _ (lin3e39_inst.lamT (S j)-1));[|apply lin3xx0_root.odd_rel;[lia|apply lin3xy4_adic.lam_even]].
 revert Dv Dc. clear. generalize (lin3e39_inst.lamT (S j)) (lin3e39_inst.kapT k (S j)) (lin3e39_inst.cT k (S j)) v. intros l kp c w Dv Dc.
 replace ((l-1)*(w-c))%Z with (((l-1)*w+kp)-(kp+(l-1)*c))%Z by ring. apply Z.divide_sub_r;[exact Dv|exact Dc].
Qed.
Section Row.
Variables (k j:nat) (d:ldat) (r:Z) (u m:nat).
Hypothesis K : 6<=k.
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
Hypothesis Ph : u=t+3.
Hypothesis H : lin3xy4_cell.cellDate d r u m (S j).
(* the two early dates of the slot are far from their marks *)
Hypothesis Far : lin3xy9_clock.readyAt k (S j) (u-2).
Let RA : lin3e42_fast.RegA P := proj1 H.
Let Pl : lin3e725_tag.plainRow d r := proj1 (proj2 H).
(* two powers: V = 16 (k + j + 6) *)
Local Notation a0 := (Z.of_nat k+Z.of_nat j+6)%Z.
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
 pose proof dates_far as (D1 & D2). pose proof (lin3xy4_cell.room_pk k j K J) as R. pose proof (proj1 (proj1 Pl)) as Ld.
 assert (T1:(1<=2^Z.of_nat (S j))%Z) by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S j)) ltac:(lia) ltac:(lia));lia).
 assert (G:forall w,(a0<=2^Z.of_nat (S j)*w)%Z -> (16*a0<=16*2^Z.of_nat (S j)*w)%Z) by (intros w Hw;rewrite <-Z.mul_assoc;lia).
 split;[refine (row_adic k j d r (S t) (S t/2) a0 (16*a0) K Ld El Ek _ _ R (G _ D1))|refine (row_adic k j d r (S (S t)) (S (S t)/2) a0 (16*a0) K Ld El Ek _ _ R (G _ D2))];try (apply Nat.Div0.div_le_upper_bound;(clear;lia));(clear - K;lia).
Qed.
Hypothesis Lo : (3999*X<150*(12*Z.of_nat P+16+4*y))%Z.
Hypothesis Hi : (15*(12*Z.of_nat P+16+4*y)<=472*X)%Z.
(* The thin set holds no row *)
Local Notation g1 := (lin3xy4_rest.restForm P y b c).
Let E : lin3xw4_even.evenRow d r u (S j) := lin3xy4_cell.even d r u m (S j) H.
Let L : lin3xy4_cell.stripRow d y u := lin3xy4_cell.strip d r u m (S j) H.
Theorem rest_thin : ~lin3xw8b_num.thin7 P (Z.to_N g1).
Proof. exact (lin3xy4_cell.thin_none k j P y b c K J Ep price_adic RA (proj2 (proj2 (lin3xy4_cell.rest_even d r u (S j) E Ph Lo Hi)))). Qed.
Local Notation slot := (lin3xw4_visit.deepSlot (fun P0=>lin3xu2_row.cascadeBack P0 0) d y (lin3e729_caller.returnFields d r u)).
Theorem cell_read mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg lin3f27_link.FV slot.
Proof. exact (lin3xy4_cell.read_even d r u (S j) E L Ph Lo Hi rest_thin mg). Qed.
End Row.
End lin3xz0_cell.

Module lin3xz1_plain.
(* The unpaid row below AP whose date is one before its last date: an odd date (quiet: gap and crossed slot), and a date 2 mod 4 whose visit is spent (paidFields).  The row (d,r), the date x, the index i are arguments.
   odd_visit   : slot = the gap of the date's own marker, then crossOf; exits lowFront (from FE / KV), oddF1 (from F1).
   spent_visit1 : slot = paidFields; exits F1 (from FE / KV), FV (from F1). *)
(* one more saved gap before a slot *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e223_place lin3e227_upper lin3e573_order lin3e659_bound lin3e717_paid lin3e594_prefix
 lin3e716_iter lin3e725_tag lin3e727_six lin3e257_budget lin3e766_roll lin3e729_slots lin3f10_guard lin3f27_link lin3f27_fold lin3h97_scan
 lin3h97_link lin3e93_sweep lin3e714_train lin3i42_link lin3i42_low lin3i03_meter lin3i03_scan lin3i44_tape lin3v11_tie lin3v11_tierows lin3v13_link
 lin3x92_scan lin3xv4_link.
Local Notation AP := lin3e9_unit.AP.
Local Notation gapAt := lin3e657_gap.gapAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation slotE := lin3xz1_walk.slotE.
Local Notation slotF1 := lin3xz1_walk.slotF1.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation lowFront := lin3xe2_row.lowFront.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Transparent rearAfter savedCount.
Lemma gap_E P mg g v f : 128<=P -> rOK mg -> rOK (mg+1) -> taggedGap P g -> botOKG P (FE,3) v -> botG (FE,3) v=(f,3) -> slotE P mg f (fun T=>trailRuns [g] (slotRuns P v T)).
Proof.
 intros L R0 R1 Tg Bg Fb y s Lo Hi A.
 assert (M:exists e y1,vtrain s [g]=Some e /\ stateG mg P (FE,3) y1 e /\ y<=y1<=S y).
 { destruct A as [A|A].
   - destruct (gaps_G mg P (FE,3) [g] y s R0 L (Forall_cons _ Tg (Forall_nil _)) ltac:(unfold Pnx in Lo;lia) ltac:(cbn [length];lia) Logic.I A) as (e & E1 & M1). cbn [length gapsG gapAdjG fst snd] in M1. do 2 eexists. split;[exact E1|]. split;[exact M1|lia].
   - destruct (gaps_G mg P (FV,3) [g] (S y) s R0 L (Forall_cons _ Tg (Forall_nil _)) ltac:(unfold Pnx in Lo;lia) ltac:(cbn [length];lia) (or_introl eq_refl) A) as (e & E1 & M1). cbn [length gapsG gapAdjG fst snd Nat.eqb] in M1. do 2 eexists. split;[exact E1|]. split;[exact M1|lia]. }
 destruct M as (e & y1 & E1 & M1 & Y1).
 destruct (lin3i44_link.bottom_linkG mg P (FE,3) v y1 e R0 R1 L Bg ltac:(lia) ltac:(lia) M1) as (o & l & e2 & y2 & B1 & B2 & B3 & B4 & B5). rewrite Fb in B2.
 do 3 eexists. exists y2. split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E1) B1)|]. split;[exact B2|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,B5. reflexivity.
Qed.
Lemma gap_F1 P mg g v f : 128<=P -> rOK mg -> rOK (mg+1) -> taggedGap P g -> botOKG2 P (F1,3) v -> botG2 (F1,3) v=(f,3) -> slotF1 P mg f (fun T=>trailRuns [g] (slotRuns P v T)).
Proof.
 intros L R0 R1 Tg Bg Fb y s Lo Hi A.
 destruct (gaps_G mg P (F1,3) [g] y s R0 L (Forall_cons _ Tg (Forall_nil _)) ltac:(unfold Pnx in Lo;lia) ltac:(cbn [length];lia) Logic.I A) as (e & E1 & M1). cbn [length gapsG gapAdjG fst snd] in M1.
 destruct (lin3v11_tie.bottom_linkG2 mg P (F1,3) v (y+1-0) e R0 R1 L Bg ltac:(lia) ltac:(lia) M1) as (o & l & e2 & y2 & B1 & B2 & B3 & B4 & B5). rewrite Fb in B2.
 do 3 eexists. exists y2. split;[exact (StepM_trans _ _ _ _ _ _ _ (trainM_ok _ _ _ E1) B1)|]. split;[exact B2|]. split;[lia|]. split;[lia|].
 intro T. rewrite lin3e20_zone.trailRuns_den,lin3e331_unit.markers,B5. reflexivity.
Qed.
Definition plainDate d r (x i:nat) : Prop := let y:=rowPrice d r x in
 lin3e42_fast.RegA (dP d) /\ lin3e725_tag.plainRow d r /\ lin3e729_row.readyRow d r i x (S x) /\ 12<=x /\ (y<=AP (dP d))%Z /\ (y<tollL (dP d))%Z /\
 (forall a,1<=a<x -> lin3e722_price.earlyPrice (dP d) (rowPrice d r a)) /\ lin3f56_lean.clearOK d r (S x).
Definition oddF1 (x:nat) : lin3f27_link.front := if x mod 4 =? 1 then FE else F1.
Section Plain.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : plainDate d r x i.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Lemma facts : 976<=P /\ P mod 4=0 /\ (2<=dlam d)%Z /\ lin3e664_prefix.viable d r /\ lin3e318_three.rapid d /\ lin3e695_drop.linedUp d /\ x/2<=x /\ (0<=y)%Z.
Proof.
 pose proof H as (R & Pl & Rd & X12 & _). destruct (Rd ltac:(lia)) as (V & L & Rp & _ & Li & _). assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 split;[exact (proj1 (proj1 R))|]. split;[exact (proj1 (proj2 Pl))|]. split;[rewrite L;apply lin3e40_w4.lamT_ge|]. split;[exact V|]. split;[exact Rp|]. split;[exact Li|]. split;[exact Hx|].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r x (x/2) V Hx)).
Qed.
Lemma marks_low a : a<=x/2 -> (valueAt d r x a<=AP P)%Z.
Proof.
 intro A. destruct facts as (_ & _ & _ & V & _ & _ & Hx & _). pose proof H as (_ & _ & _ & X12 & Cap & _).
 refine (Z.le_trans _ _ _ _ Cap). change y with (valueAt d r x (x/2)).
 exact (lin3e573_order.mark_order d r x a x (x/2) (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) Hx (le_n _) ltac:(lia)).
Qed.
Lemma tags_half : lin3e725_tag.pricesFit d r (S x) (x/2).
Proof. destruct facts as (_ & _ & _ & _ & _ & _ & Hx & _). exact (lin3e725_tag.tags_before d r x (x/2) (proj1 (proj2 H)) Hx (fun a A=>marks_low a (Nat.lt_le_incl _ _ A))). Qed.
Lemma own_gap : taggedGap P (gapAt d r (S x) (x/2)).
Proof.
 destruct facts as (Big & D4 & _ & V & _ & _ & Hx & Y0). pose proof H as (R & Pl & _ & X12 & Cap & _).
 unfold gapAt. replace (S x-1) with x by lia. apply lin3e715_saved.tagged_price;[exact (proj1 R)|exact D4| |exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia))].
 exact (conj Y0 Cap).
Qed.
(* ---- an odd date *)
Definition oddSlot (T:list run) : list run := trailRuns [gapAt d r (S x) (x/2)] (slotRuns P (crossOf d r x) T).
Section Odd.
Hypothesis Od : x mod 2=1.
Lemma odd_slot : botOKG P (FE,3) (crossOf d r x) /\ botG (FE,3) (crossOf d r x)=(lowFront x,3) /\ botOKG2 P (F1,3) (crossOf d r x) /\ botG2 (F1,3) (crossOf d r x)=(oddF1 x,3).
Proof.
 destruct facts as (Big & D4 & L2 & _ & _ & _ & _ & Y0). pose proof H as (R & Pl & _ & X12 & Cap & _ & Pay & _).
 unfold crossOf,lowFront,oddF1. destruct (lin3v18_slot.odd_phase x ltac:(lia) Od) as (j & [E|E]).
 - pose proof (lin3v18_slot.cross_none d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 1. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j) with (1+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   assert (Ef:exists n G,lin3e729_caller.returnFields d r x=(n,G,None,None)).
   { pose proof (lin3i49_form.ret_cut d r j 0 ltac:(lia)) as F. rewrite Nat.add_0_r,<-E,lin3i41_prices.fields_none in F. rewrite F. do 2 eexists. reflexivity. }
   destruct Ef as (n & G & Ef). rewrite Ef in C|-*. cbn [Nat.eqb].
   destruct C as (A & B). cbn [botOKG botG botOKG2 botG2 fst snd] in *. injection B as Rn. destruct A as (_ & _ & A3 & A4).
   split;[split;[reflexivity|split;[discriminate|exact (conj A3 A4)]]|]. split;[rewrite Rn;reflexivity|]. split;[split;[reflexivity|split;[discriminate|exact (conj A3 A4)]]|rewrite Rn;reflexivity].
 - pose proof (lin3v18_slot.cross_word d r j R D4 L2 y ltac:(rewrite <-E;exact Pay) (conj Y0 Cap)) as C. rewrite <-E in C.
   replace (x mod 4) with 3. 2:{ rewrite E. unfold lin3e565_seed.thirdDate. replace (9+4*j+2) with (3+(2+j)*4) by lia. rewrite Nat.Div0.mod_add. reflexivity. }
   assert (Ef:exists n G g,lin3e729_caller.returnFields d r x=(n,G,None,Some g)).
   { pose proof (lin3i49_form.ret_cut d r j 2 ltac:(lia)) as F. rewrite <-E,(lin3i41_prices.fields_word d r j L2) in F. rewrite F. do 3 eexists. reflexivity. }
   destruct Ef as (n & G & g & Ef). rewrite Ef in C|-*. cbn [Nat.eqb].
   destruct C as (A & B). cbn [botOKG botG botOKG2 botG2 fst snd] in *. destruct A as (_ & A3 & A4).
   split;[exact (conj eq_refl (conj A3 A4))|]. split;[reflexivity|]. split;[split;[right;exact (conj eq_refl D4)|exact (conj A3 A4)]|reflexivity].
Qed.
Lemma odd_E mg : rOK mg -> rOK (mg+1) -> slotE P mg (lowFront x) oddSlot.
Proof. intros A0 A1. destruct facts as (Big & _). destruct odd_slot as (A & B & _). exact (gap_E P mg _ _ _ ltac:(lia) A0 A1 own_gap A B). Qed.
Lemma odd_F1 mg : rOK mg -> rOK (mg+1) -> slotF1 P mg (oddF1 x) oddSlot.
Proof. intros A0 A1. destruct facts as (Big & _). destruct odd_slot as (_ & _ & A & B). exact (gap_F1 P mg _ _ _ ltac:(lia) A0 A1 own_gap A B). Qed.
Theorem odd_visit A R z c : lin3e647_price.priceStop d r (S x) x -> lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (afterPasses d r (S x) (x/2) (S x) (oddSlot R)) (S x) [] dst.
Proof.
 intros St Fl Wk Sa Rt. pose proof H as (_ & _ & Rdy & X12 & Cap & Tl & _).
 destruct (lin3e766_view.retry_row A d r i x (S x) R z c [] Fl Wk ltac:(lia) St Rdy (fun _=>or_introl Od) Sa Rt) as (dst & Run & Out). exists dst. split;[exact Run|].
 unfold lin3e766_view.retryRow,lin3e766_roll.returnedRuns in Out. rewrite (proj2 (Nat.ltb_lt x (S x)) (Nat.lt_succ_diag_r x)),(proj2 (Z.ltb_lt _ _) Tl) in Out. cbn [andb runsZ] in Out.
 unfold oddSlot,crossOf. destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] b]. rewrite (lin3w36_row.cross_shape d r x b R Cap n G) in Out. exact Out.
Qed.
End Odd.
End Plain.
End lin3xz1_plain.

Module lin3xz1_spent.
(* The unpaid row at a date 2 mod 4, one before its last date, whose visit is spent.  The row (d,r), the date x, the index i are arguments (lin3xz1_plain.plainDate).
   spent_visit1 : the visit (premises of lin3xu8_visit.spent_visit: trainPrice, room); spent_E, spent_F1 : the slot is read from FE or KV (exit F1) and from F1 (exit FV). *)
Import List lin3e573_order lin3e669_align lin3e722_cap lin3e723_intro lin3e41_fin lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow
 lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3f10_guard lin3e659_bound lin3e716_iter lin3e38_lvl lin3e653_start lin3e93_sweep lin3e725_tag
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3f27_link lin3e767_fund lin3xu0_walk lin3r_rules.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Opaque lin3e27_geo.lam2 valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX
 p4 lin3e111_marg.BQ.
Section Spent.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Local Notation P := (dP d).
Definition fields : lin3e257_budget.fields := lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x).
Theorem spent_slot : x mod 4=2 -> lin3i42_link.botOKG (dP d) (FE,3) (fields).
Proof.
 intro M4. unfold fields. pose proof H as (Rg & Pl & _ & X12 & Cap & Tl & early & _). pose proof (lin3xz1_plain.facts d r x i H) as (_ & _ & lam2 & _).
 set (P:=dP d).
 assert (R:RegA P) by exact Rg.
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D.
 set (h:=thirdLength x).
 assert (Y:x=S (thirdDate h)).
 { unfold h,thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 change (rowPrice d r x<lin3e227_upper.tollL P)%Z in Tl.
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat P)%Z) by lia.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 pose proof early as Pay. change (dP d) with P in Pay.
 assert (H4:thirdDate h=localDate h+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate h)) ltac:(clear - H4 Y h;lia)) (Pay (S (S (localDate h))) ltac:(clear - H4 Y h;lia)) (Pay (localDate h+3) ltac:(clear - H4 Y h;lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate h) (rowGap d r h)) /\ residueB P (savedAt d r (thirdDate h) (rowGap d r h))=3).
 { rewrite <-(kept_gap d r h lam2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate h) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(clear - P;lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate h) (rowGap d r h)).
 { unfold slotFee. cbv zeta. fold h P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot. fold P. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(clear;lia) ltac:(clear - L128 P;lia));(clear - H0 P;lia)).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r x) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
     assert (J0:(0<=(128*A+1)*b+O1)%Z) by (clear - A1 O Y0;nia).
     rewrite (Z2N.id _ J0). nia.
   + assert (Q:(64*p4 (2*P+4)<=p4 (Pnx P))%Z).
     { unfold Pnx. replace (4*P+8) with ((2*P+4)+(2*P+4)) by lia. assert (N3:3<=2*P+4) by lia. revert N3. generalize (2*P+4). intros n N3.
       rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by (clear - N3;lia).
       assert (S6:(4^3<=4^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;(clear - N3;lia)).
       change (4^3)%Z with 64%Z in S6. revert S6. generalize (4^Z.of_nat n)%Z. clear. intros. nia. }
     revert G1 Q. generalize (p4 (Pnx P)) (p4 (2*P+4)). clear. intros. lia.
 - split;[exact Pb|]. split;[exact (proj1 (proj2 R))|exact Rb].
Qed.
Hypothesis M4 : x mod 4=2.
Lemma spent_shape : exists n G g,fields=(n,G,None,Some g).
Proof. pose proof (spent_slot M4) as B. unfold fields,lin3f34_rows.paidFields,lin3e767_walk.spentSlot in *. do 3 eexists. reflexivity. Qed.
Lemma spent_E mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg F1 (slotRuns P fields).
Proof.
 intros A0 A1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). apply lin3xz1_walk.plain_E;[lia|exact A0|exact A1|exact (spent_slot M4)|].
 destruct spent_shape as (n & G & g & ->). reflexivity.
Qed.
Lemma spent_F1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg FV (slotRuns P fields).
Proof.
 intros A0 A1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). pose proof (spent_slot M4) as B. destruct spent_shape as (n & G & g & E). rewrite E in *.
 apply lin3xz1_walk.plain_F1;[(clear - Big;lia)|exact A0|exact A1| |reflexivity]. destruct B as (_ & B). split;[right;reflexivity|exact B].
Qed.
Theorem spent_visit1 A R z c : (dM d<rowPrice d r x)%Z -> lin3e774_inside.trainPrice d (rowPrice d r x) -> (lin3e34_tr.MRof P (rowPrice d r x)<=Z.of_N (slotFee d r x)-4)%Z ->
 lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (slotRuns P fields R)) (S x) [] dst.
Proof.
 intros Q Tp Rm Fl Wk Sa Rt. pose proof H as (_ & _ & Rdy & X12 & _ & Tl & _).
 assert (Ev:x mod 2=0) by (pose proof (Nat.div_mod_eq x 4);replace x with (2*(2*(x/4)+1)) by lia;rewrite Nat.mul_comm;apply Nat.Div0.mod_mul).
 assert (Ph:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
 { unfold thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 destruct (lin3xu8_visit.spent_visit A d r i x (S x) R z c Fl Wk ltac:(lia) Ph Rdy (conj Q Tl) Tp Rm Sa Rt) as (dst & Run & Out). exists dst. split;[exact Run|].
 unfold lin3f27_link.rowRuns in Out. rewrite (lin3xd7_spent.half_evenS x Ev) in Out. exact Out.
Qed.
End Spent.
End lin3xz1_spent.

Module lin3xz6_carry.
(* The carrying row one before its last date.  Any row (d,r), date x = 0 mod 4, last date S x, price with 15 A <= 352 X; premises lin3xz1_plain.plainDate and the three gates of the visit.
     carry_visit1 : the visit: the row above takes its extra visit (R -> U), the slot is the bare gap. The walks over it: lin3xz1_near.near_walk.
   No bound on the date but 12 <= x. *)
Import List lin3e573_order lin3e669_align lin3e722_cap lin3e723_intro lin3e41_fin lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e41_tow
 lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3f10_guard lin3e659_bound lin3e716_iter lin3e38_lvl lin3e653_start lin3e93_sweep lin3e725_tag
 lin3e570_block lin3e722_price lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr
 lin3f27_link lin3e767_fund lin3xu0_walk lin3r_rules.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation slotE := lin3xz1_walk.slotE.
Local Notation slotF1 := lin3xz1_walk.slotF1.
Local Opaque lin3e27_geo.lam2 valueAt lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX
 p4 lin3e111_marg.BQ.
Section Carry.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Hypothesis M4 : x mod 4=0.
Local Notation P := (dP d).
Local Notation y := (rowPrice d r x).
Local Notation t := (thirdDate (thirdLength x)).
Local Notation g := (feeAt d r t).
Local Notation gf := (savedAt d r t (rowGap d r (thirdLength x))).
Local Notation gap := (lin3e768_pass.backGap P y g).
Hypothesis Ch : (15*lin3e772_index.chargeAt P y<=352*4^Z.of_nat P)%Z.
Lemma phase0 : x=t+3.
Proof. pose proof H as (_ & _ & _ & X12 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma even0 : x mod 2=0.
Proof. pose proof (Nat.div_mod_eq x 4). replace x with (2*(x/4)*2) by lia. apply Nat.Div0.mod_mul. Qed.
Lemma gap_size : (Z.of_N gap=lin3e257_div.token P y g-2)%Z /\ (p4 P<=Z.of_N gap<=64*p4 (Pnx P))%Z /\ lin3e105_skel.rN gap=3.
Proof.
 pose proof H as (Rg & Pl & _ & X12 & _ & _ & Early & _). destruct (lin3xz1_plain.facts d r x i H) as (Big & D4 & _ & _ & _ & _ & Hx & Y0). pose proof phase0 as Ph.
 assert (Ym:(y mod 4=3)%Z) by exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)).
 pose proof (lin3xv7_slot.edge_token P _ _ y Rg D4 (Early (S t) ltac:(lia)) (Early (S (S t)) ltac:(lia)) Y0 Ym Ch) as Tk. cbv zeta in Tk. destruct Tk as (Gb & Gm).
 change (p4 P<=lin3e257_div.token P y g-2<=64*p4 (Pnx P))%Z in Gb. change ((lin3e257_div.token P y g-2) mod 4=3)%Z in Gm.
 pose proof (lin3f27_link.p4_nonneg P) as Q0. assert (Gz:Z.of_N gap=(lin3e257_div.token P y g-2)%Z) by (unfold lin3e768_pass.backGap;lia).
 split;[exact Gz|]. split;[rewrite Gz;exact Gb|]. unfold lin3e105_skel.rN. rewrite <-Gz in Gm. change 4%Z with (Z.of_N 4) in Gm. rewrite <-N2Z.inj_mod in Gm. lia.
Qed.
Lemma carry_slot mg : rOK mg -> rOK (mg+1) -> lin3xx7_law.slotRead P mg FE (trailRuns [gap]).
Proof.
 intros R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct gap_size as (_ & Gb & Gr). exists 1. split;[lia|]. split;[lia|]. intros q s Q Lim A.
 exact (lin3xy4_read.gap_read mg P gap q s R0 R1 ltac:(lia) Gr Gb Q Lim A).
Qed.
Lemma carry_E mg : rOK mg -> rOK (mg+1) -> slotE P mg FE (trailRuns [gap]).
Proof. intros R0 R1. exact (lin3xz1_walk.slotE_of _ _ _ _ (carry_slot mg R0 R1)). Qed.
Lemma carry_F1 mg : rOK mg -> rOK (mg+1) -> slotF1 P mg F1 (trailRuns [gap]).
Proof.
 intros R0 R1 q s Q Lim A. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct gap_size as (_ & Gb & Gr).
 destruct (lin3xz6_read.gap_read1 1 mg P gap q s R0 R1 ltac:(lia) Gr Gb Q Lim A) as (o & l & e & S1 & S2 & S3). exists o,l,e,(q+1). split;[exact S1|]. split;[exact S2|]. split;[lia|]. split;[lia|exact S3].
Qed.
(* the visit: R is the ledger of the row above before its extra visit, U after it *)
Theorem carry_visit1 A R U z c : (dM d<y)%Z -> lin3e774_inside.trainPrice d y -> lin3e769_ready.slotReady P y g -> (0<=lin3e230_cost.thirdGap P gf)%Z ->
 lin3e672_lean.walks (Pnx P) (lin3e525_tick.further P y g gf) [] R [] U ->
 lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (trailRuns [gap] U)) (S x) [] dst.
Proof.
 intros Q Tp Sl Rm Up Fl Wk Sa Rt. pose proof H as (_ & _ & Rdy & X12 & _ & Tl & _).
 destruct (lin3xu8_visit.carry_visit A d r i x (S x) R z c U Fl Wk ltac:(lia) phase0 Rdy (conj Q Tl) Tp Sl Rm Up Sa Rt) as (dst & Run & Out). exists dst. split;[exact Run|].
 unfold lin3f27_link.rowRuns in Out. rewrite (lin3xd7_spent.half_evenS x even0) in Out. exact Out.
Qed.
End Carry.
End lin3xz6_carry.

Module lin3ze2_plain.
(* The child reads the slots of an unpaid row below AP, one before its last date, from KE / KV head 0 (zeroL) and from K1 head 1 (oneL).
   odd_reads   : an odd date (lin3xz1_plain.oddSlot: the gap of its own marker, then a fee train or a fee and the older word); exits lowFront, oddF1;
   spent_reads : a date 2 mod 4 whose visit is spent (lin3xz1_spent.fields: a marker and the older word); exits F1, FV;
   carry_reads : a date 0 mod 4 whose visit leaves one bare gap (lin3xz6_carry); exits FE, F1.
   The row (d,r) and the date are arguments. *)
(* one saved gap *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e105_skel lin3e111_marg lin3e123_tg lin3e525_tick lin3e573_order lin3e714_train
 lin3e714_reserve lin3e714_step lin3e93_sweep lin3f10_guard lin3f23_read lin3e136_foldv lin3e131_foldw.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation frontX := lin3xu3_core.frontX.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation zeroL := (lin3xz1_drops.eRead 0).
Local Notation oneL := (lin3xz1_drops.f1Read 0).
Local Notation transL := lin3f79_base.StepOKL_trans.
Local Notation itemL := lin3f79_base.vitemVC_okL.
Local Notation priceA := lin3e722_place.priceA.
Local Notation priceB := lin3e723_intro.priceB.
Local Notation residueB := lin3e723_intro.residueB.
Local Notation ChSz := lin3e39_sz.ChSz.
Local Opaque p4 BQ.
Lemma gap_X mg P g y s : rOK mg -> 128<=P -> taggedGap P g -> 64<=y -> y+2<=limit P -> frontX 0 mg P y s -> exists e,vtrain s [g]=Some e /\ frontAt mg P FE (S y) e.
Proof.
 intros R0 L Tg Y Lim H. assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia). destruct H as [H|H].
 - destruct (lin3f27_link.gaps_front mg P FE [g] y s R L (Forall_cons _ Tg (Forall_nil _)) Y ltac:(cbn [length];lia) H) as (e & E & M). cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M.
   exists e. split;[exact E|]. replace (S y) with (y+1-0) by lia. exact M.
 - destruct (lin3f27_link.gaps_front mg P FV [g] (S y) s R L (Forall_cons _ Tg (Forall_nil _)) ltac:(lia) ltac:(cbn [length];lia) H) as (e & E & M). cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M.
   exists e. split;[exact E|]. replace (S y) with (S y+1-1) by lia. exact M.
Qed.
Lemma gap_1 mg P g y s : rOK mg -> 128<=P -> taggedGap P g -> 64<=y -> y+2<=limit P -> margin mg (p4 P) K1 1 y 3 s -> exists e,vtrain s [g]=Some e /\ frontAt mg P F1 (S y) e.
Proof.
 intros R0 L Tg Y Lim H. assert (R:(1<=mg)%Z) by (unfold rOK in R0;lia).
 destruct (lin3f27_link.gaps_front mg P F1 [g] y s R L (Forall_cons _ Tg (Forall_nil _)) Y ltac:(cbn [length];lia) H) as (e & E & M). cbn [length lin3f27_link.afterGaps lin3f27_link.gapAdj] in M.
 exists e. split;[exact E|]. replace (S y) with (y+1-0) by lia. exact M.
Qed.
Lemma fee_two P y : 128<=P -> lin3i42_link.feeRange P y -> rN y=3 -> lin3f54_fee.feeOK2 P y.
Proof. intros L (A & B) C. split;[|exact (conj B C)]. intros q Q. pose proof (lin3e707_cost.small_cost P q L Q) as S0. lia. Qed.
(* A gap, then the crossed slot of an odd date: G = the six marker, a fee, and the older word or none *)
Definition crossOK P (y:N) (b:option N) : Prop := match b with None => lin3i42_link.feeRange P y /\ rN y=3 | Some h => lin3h97_link.pairOK P y h end.
Lemma cross_X mg P g y b n : rOK mg -> rOK (mg+1) -> 128<=P -> taggedGap P g -> crossOK P y b -> zeroL P mg (match b with None => FV | Some _ => F1 end) (fun T=>trailRuns [g] (slotRuns P (n,sixGap P,Some y,b) T)).
Proof.
 intros R0 R1 L Tg C w s Q Lim H. destruct (gap_X mg P g w s R0 L Tg ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (e & E & M). destruct b as [h|];cbn [crossOK] in C.
 - destruct (lin3i24_link.pair_plain mg P y h (S w) e R0 L C ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+3*P+7). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. rewrite D. reflexivity.
 - destruct C as (Fr & Y3). destruct (lin3f80_f54_fee.bottom_fee2 mg P FE y (S w) e R0 L ltac:(discriminate) (fee_two P y L Fr Y3) ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+P+4). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. cbn [runsB]. rewrite D. reflexivity.
Qed.
Lemma cross_1 mg P g y b n : rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> taggedGap P g -> crossOK P y b -> oneL P mg (match b with None => FE | Some _ => F1 end) (fun T=>trailRuns [g] (slotRuns P (n,sixGap P,Some y,b) T)).
Proof.
 intros R0 R1 L D4 Tg C w s Q Lim H. destruct (gap_1 mg P g w s R0 L Tg ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (e & E & M). destruct b as [h|];cbn [crossOK] in C.
 - destruct (lin3v23_word.pair_one1 mg P y h (S w) e R0 R1 L D4 C ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+3*P+9). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. rewrite D. reflexivity.
 - destruct C as (Fr & Y3). destruct (lin3f80_f54_fee.bottom_fee2 mg P F1 y (S w) e R0 L ltac:(discriminate) (fee_two P y L Fr Y3) ltac:(lia) ltac:(lia) M) as (o & l & e2 & Run & M2 & D).
   do 2 eexists. exists e2,(S w+P+4). split;[exact (transL _ _ _ _ _ _ _ (lin3f79_base.vtrainC_okL _ _ _ E) Run)|]. split;[exact M2|]. split;[lia|]. split;[lia|].
   intro T. rewrite trailRuns_den,lin3e331_unit.markers. unfold lin3e729_slots.slotRuns. cbn [runsB]. rewrite D. reflexivity.
Qed.
(* one marker read from KE or KV, the carrier lifted: stays on KE *)
Lemma mark_X mg P G w s : rOK mg -> rOK (mg+1) -> 512<=P -> (p4 P<=Z.of_N G<=64*p4 (Pnx P))%Z -> Z.to_nat (mg-536870912)+(Pnx P+36)<=w -> w+4*P+13<=limit P -> frontX 0 mg P w s ->
 exists a,vitemV s (VW (WM G))=Some a /\ margin (mg+1) (p4 (Pnx P)) KE 0 (S w) (rN G) a.
Proof.
 intros R0 R1 L Gb Y Lim H. assert (M9:(0<=mg)%Z) by (unfold rOK in R0;lia). set (Q:=Pnx P) in *.
 pose proof (lin3e707_cost.small_cost P w ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0. pose proof (lin3e707_cost.small_cost P (S w) ltac:(lia) ltac:(unfold limit in Lim;lia)) as S1.
 assert (Mono:(p4 P<=p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 destruct H as [H|H].
 - pose proof (lift_any mg (p4 P) Q KE 0 w 3 s R0 (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
   exact (bank_marker (mg+1) (p4 Q) KE 0 w 3 s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold Q,Pnx in Y;lia) ltac:(discriminate) H1 ltac:(cbn [mkGc];lia) ltac:(lia)).
 - pose proof (lift_any mg (p4 P) Q KV 0 (S w) 3 s R0 (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
   exact (lin3v13_slot.rejoin_any (mg+1) (p4 Q) 0 (S w) s G ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) H1 ltac:(lia) ltac:(lia)).
Qed.
(* A marker and the older word *)
Lemma word_X mg P G g n : rOK mg -> rOK (mg+1) -> 512<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 -> zeroL P mg F1 (slotRuns P (n,G,None,Some g)).
Proof.
 intros R0 R1 L D4 ((Ga & Gb) & Gr) Pb Ch Rb w s Q Lim H. pose proof (lin3f27_link.p4_nonneg (Pnx P)) as N0.
 destruct (mark_X mg P G w s R0 R1 L ltac:(lia) Q Lim H) as (a & E & M). rewrite Gr in M.
 destruct (lin3v23_word.word_from_E0 (mg+1) P g (S w) a R1 ltac:(lia) D4 Pb Ch Rb ltac:(unfold rOK in R0;lia) ltac:(lia) M) as (e & It & M2).
 do 2 eexists. exists e,(S w+2*P+5). split;[exact (transL _ _ _ _ _ _ _ (itemL _ _ _ E) (itemL _ _ _ It))|]. split;[exact M2|]. split;[lia|]. split;[lia|].
 intro T. unfold lin3e729_slots.slotRuns. cbn [runsA]. rewrite trailRuns_den,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Lemma word_1 mg P G g n : rOK mg -> rOK (mg+1) -> 128<=P -> P mod 4=0 -> priceA P G -> priceB P g -> ChSz P -> residueB P g=3 -> oneL P mg FV (slotRuns P (n,G,None,Some g)).
Proof.
 intros R0 R1 L D4 Pa Pb Ch Rb w s Q Lim H.
 destruct (lin3v23_word.word_alone1 mg P G g w s R0 R1 L D4 Pa Pb Ch Rb Q ltac:(lia) H) as (o & l & e & Run & M & D). exists o,l,e,(w+2*P+8). split;[exact Run|]. split;[exact M|]. split;[lia|]. split;[lia|exact D].
Qed.
(* ---- the rows *)
Section Plain.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Local Notation P := (dP d).
Local Notation y := (lin3e570_row.rowPrice d r x).
Theorem odd_reads mg : x mod 2=1 -> rOK mg -> rOK (mg+1) -> zeroL P mg (lin3xe2_row.lowFront x) (lin3xz1_plain.oddSlot d r x) /\ oneL P mg (lin3xz1_plain.oddF1 x) (lin3xz1_plain.oddSlot d r x).
Proof.
 intros Od R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & D4 & _). pose proof (lin3xz1_plain.own_gap d r x i H) as Tg. destruct (lin3xz1_plain.odd_slot d r x i H Od) as (Bg & Fb & _ & F2).
 unfold lin3xz1_plain.oddSlot. unfold lin3w36_row.crossOf in *. destruct (lin3e729_caller.returnFields d r x) as [[[n G] a] b]. set (h0:=lin3e288_reserve.hold P G y) in *.
 assert (C:crossOK P h0 b /\ lin3xe2_row.lowFront x=(match b with None => FV | Some _ => F1 end) /\ lin3xz1_plain.oddF1 x=(match b with None => FE | Some _ => F1 end)).
 { destruct b as [h|];cbn [crossOK lin3i42_link.botOKG lin3i42_link.botG lin3v11_tie.botG2 fst snd] in *.
   - destruct Bg as (_ & _ & Pr). injection Fb as E1. injection F2 as E2. split;[exact Pr|]. split;symmetry;assumption.
   - destruct Bg as (_ & _ & _ & Fr). injection Fb as E1 E3. injection F2 as E2. split;[split;[exact Fr|exact E3]|]. split;symmetry;assumption. }
 destruct C as (C & -> & ->). split;[exact (cross_X mg P _ _ b _ R0 R1 ltac:(lia) Tg C)|exact (cross_1 mg P _ _ b _ R0 R1 ltac:(lia) D4 Tg C)].
Qed.
Theorem spent_reads mg : x mod 4=2 -> rOK mg -> rOK (mg+1) -> zeroL P mg F1 (slotRuns P (lin3xz1_spent.fields d r x)) /\ oneL P mg FV (slotRuns P (lin3xz1_spent.fields d r x)).
Proof.
 intros M4 R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). pose proof (lin3xz1_spent.spent_slot d r x i H M4) as B. destruct (lin3xz1_spent.spent_shape d r x i H M4) as (n & G & g & E). rewrite E in *.
 cbn [lin3i42_link.botOKG] in B. destruct B as (_ & D4 & Pa & Pb & Ch & Rb). split;[exact (word_X mg P G g n R0 R1 ltac:(lia) D4 Pa Pb Ch Rb)|exact (word_1 mg P G g n R0 R1 ltac:(lia) D4 Pa Pb Ch Rb)].
Qed.
Local Notation gap := (lin3e768_pass.backGap P y (lin3e570_slots.feeAt d r (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x)))).
Theorem carry_reads mg : x mod 4=0 -> (15*lin3e772_index.chargeAt P y<=352*4^Z.of_nat P)%Z -> rOK mg -> rOK (mg+1) -> zeroL P mg FE (trailRuns [gap]) /\ oneL P mg F1 (trailRuns [gap]).
Proof.
 intros M4 Ch R0 R1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). destruct (lin3xz6_carry.gap_size d r x i H M4 Ch) as (_ & Gb & Gr). split;intros w s Q Lim A.
 - destruct (mark_X mg P gap w s R0 R1 ltac:(lia) Gb Q Lim A) as (e & E & M). rewrite Gr in M. do 2 eexists. exists e,(S w). split;[exact (itemL _ _ _ E)|]. split;[exact M|]. split;[lia|]. split;[lia|]. intro T. reflexivity.
 - destruct (lin3xz6_read.gap_read1 0 mg P gap w s R0 R1 ltac:(lia) Gr Gb Q Lim A) as (o & l & e & S1 & S2 & S3). exists o,l,e,(w+1). split;[exact S1|]. split;[exact S2|]. split;[lia|]. split;[lia|exact S3].
Qed.
End Plain.
End lin3ze2_plain.
