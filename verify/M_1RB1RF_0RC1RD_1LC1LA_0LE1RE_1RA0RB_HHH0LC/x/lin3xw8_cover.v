(* lin3xw8_cover (lin3xw8, 2026-12-25): THE ROOT COVER with the collision cell in place, over the shared base.
   rest_facts   at C = 3 on rung 0: the rest of the fee has g1 - need = 1 mod 4 (when g1 > 0), g1 <= 64 4^(Pnx P), need = 8 L_(2P+2) - 6P - 4.
   GAP_occ_three6  strip (i) of lin3xv7_cover.GAP_occ_three4 (unchanged).
   GAP_cell_thin   what is left of strip (ii) (399.9 X < 15 A <= 472 X): the rest lies in lin3xw8_pick.thinRest (explicit windows, each of width
                   below 4^(P/2) + 13 or 5w + 12 in the rest, plus one window of width X; the rest moves by about 128 X per step of the contact).
   root_cover6  lin3xv9_cover.root_cover5 with strip (ii) replaced by GAP_cell_thin.  Not a statement that the machine never halts. *)
From L3 Require lin3ya8_z_xt2_prod lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3xs6_z_e727_six lin3xs6_z_h97_link lin3xs6_z_v13_scan lin3xs6_z_i42_link lin3ya8_z_xu3_core lin3ya8_z_xu3_back lin3xu3_core.
From L3 Require lin3xt2_prod lin3xt2_site lin3xt2_read lin3xf1_root lin3x05_guard lin3x05_slot lin3x05_one lin3xe3_root lin3xu2_root lin3xu2_enter lin3xu9_visit lin3xu9_cast lin3xu9_res lin3xu3_back lin3xv7_num lin3xv7_read lin3v13_scan lin3v13_link lin3xs4_parts lin3w23_marker lin3e83_law lin3e727_six lin3i09_trail lin3h97_link lin3i03_meter lin3e716_iter lin3e720_land lin3e786_switch lin3e504_hist lin3e669_origin lin3e669_align lin3exk_root lin3exk_contact lin3xd0_row lin3xt9_core.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured lin3e227_upper lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut lin3e735_fee.middleFee lin3e288_reserve.save shortCost shortToken LpN lin3e504_hist.due.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation contact := lin3x05_guard.contact.
Local Notation slots := lin3e720_land.slots.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rN := lin3e105_skel.rN.
Local Notation bnE := lin3v07_zero.bnE.
From L3 Require lin3xv7_root lin3xu3_coll lin3e38_lvk lin3e724_tok lin3e722_place lin3e722_price lin3i24_root lin3xd0_room lin3e271_full lin3e42_fast lin3f23_bottom lin3e723_intro lin3e229_hit.
Local Open Scope Z_scope.
From L3 Require lin3xw8_read lin3xw8_fold lin3xw2_fold lin3xv7_cover lin3xv5_cover lin3xs4_parts lin3xv2_cover.
Local Open Scope nat_scope.
From L3 Require lin3xw8_root lin3xw8_pick lin3xv9_cover.
Local Open Scope nat_scope.
Theorem rest_facts k : let P:=upperP k in 7<=k -> rootDate k mod 4=3 -> k+5<P -> (contact k<=AP P)%Z -> onStrip P 0 (contact k) ->
 (512<=P)%nat /\ lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z /\
 ((0<Z.of_N (lin3xw8_root.restAt k))%Z -> ((Z.of_N (lin3xw8_root.restAt k)-lin3xw8_pick.needR P) mod 4=1)%Z) /\ (Z.of_N (lin3xw8_root.restAt k)<=64*p4 (Pnx P))%Z.
Proof.
 intros P K M J Cap On.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 fold P in S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3e724_tok.gold P _ _ RA M4 Yb Zb) as (_ & F1).
 pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu.
 change (lin3e271_full.train_cost P _ _) with g in F1.
 pose proof (lin3xv7_root.rung_facts k 0 K Odd ltac:(fold P;lia) ltac:(lia) Cap On) as Fa. fold P in Fa.
 pose proof (proj1 Rg) as B. pose proof (lin3xu3_num.need_form P Rg Ch) as Nd.
 pose proof (lin3e35_hcr.pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2)))%Z with (scale (S (2*P+2))) in E.
 assert (Sc:(scale (S (2*P+2))=64*(scale P*scale P))%Z) by (unfold scale;replace (Z.of_nat (S (2*P+2))) with (3+Z.of_nat P+Z.of_nat P)%Z by lia;rewrite !Z.pow_add_r by lia;change (4^3)%Z with 64%Z;ring).
 assert (Ne:lin3xw8_pick.needR P=(8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4)%Z) by (unfold lin3xw8_pick.needR;lia).
 split;[lia|]. split;[exact Ne|].
 assert (Md:exists zz,Z.of_nat P=(4*zz)%Z). { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [zz Ez]. exists (Z.of_nat zz). lia. }
 unfold lin3xw8_root.restAt. fold P. rewrite S3. destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _ & _ & _ & Cb & C4 & _).
 replace q with (P+(P-n)) by lia. set (cost:=shortCost (P+(P-n)) n T) in *.
 assert (Gu:(Z.of_N g<=64*p4 (Pnx P))%Z) by (pose proof (lin3f27_link.p4_nonneg (Pnx P));lia).
 split.
 - intro Pos. rewrite Z2N.id in * by lia. destruct Md as (zz & Md). clear - F1 C4 Ne Md. lia.
 - destruct (Z_le_gt_dec 0 (Z.of_N g-4-cost)) as [H|H];[rewrite Z2N.id by exact H;lia|pose proof (lin3f27_link.p4_nonneg (Pnx P));lia].
Qed.
Section Gaps6.
Variable k : nat.
Local Notation X := (4^Z.of_nat (upperP k))%Z.
Local Notation A := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Definition GAP_occ_three6 : Prop := rootDate k mod 4=3 /\ (23*X<4*contact k /\ 15*A<=352*X)%Z.
Definition GAP_cell_thin : Prop := rootDate k mod 4=3 /\ (3999*X<150*A /\ 15*A<=472*X)%Z /\ lin3xw8_pick.thinRest (upperP k) (lin3xw8_root.restAt k).
End Gaps6.
Section Cover6.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem cell_cover mm : lin3xs4_parts.Vis n0 mm -> C mod 4=3 -> (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*contact k))%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ GAP_cell_thin k.
Proof.
 intros V M Lo Hi. pose proof (lin3xv5_cover.K7 n0 z Kz) as K.
 assert (Odd:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _).
 destruct (rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
 destruct (lin3xw8_pick.pick P _ L Ne Res Up) as [T|RC].
 - right. split;[exact M|]. split;[lia|exact T].
 - left. exact (lin3xw8_root.rung0_ok n0 z Kz P64 mm V M Lo Hi RC).
Qed.
Theorem root_cover6 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ GAP_occ_three6 k \/ GAP_cell_thin k \/ lin3xv9_cover.GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3xv9_cover.root_cover5 n0 z Kz P64 mm V) as [O|[G|[G|[G|G]]]].
 - left. exact O.
 - right. left. exact G.
 - destruct G as (M & [S1|S2]);[do 2 right;left;exact (conj M S1)|].
   destruct (cell_cover mm V M (proj1 S2) (proj2 S2)) as [O|T];[left;exact O|do 3 right;left;exact T].
 - do 4 right. left. exact G.
 - do 5 right. exact G.
Qed.
End Cover6.
