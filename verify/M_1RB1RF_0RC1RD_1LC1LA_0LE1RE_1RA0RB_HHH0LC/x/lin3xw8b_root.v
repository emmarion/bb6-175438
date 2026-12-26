(* lin3xw8b_root (lin3xw8b, 2026-12-25): THE ROOT PART AT C = 3 mod 4 ON RUNG 0 WITH POLYNOMIAL FLOORS: lin3xw8_root with
   room7 (the rest holds the word of size 2P + 2 with thinF P to spare) in place of roomAt, and rung_takes (some rung w with thinF P <= 6 L_w takes the rest;
   e_w >= thinF P only at w = 2P + 2) in place of cellAt.  restAt is lin3xw8_root.restAt.
   rung0_ok7 concludes ROOT_OK (a walk of the machine and the law of the visit).  Not a statement that the machine never halts. *)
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
From L3 Require lin3xw8b_num lin3xw8b_read.
From L3 Require Import lin3xw8_root.
Local Open Scope nat_scope.
Local Opaque lin3xw8b_num.thinF.
Theorem rung_read7 x0 mg k j g r y s : let P:=upperP k in let x:=contact k in x0<=1 -> 7<=k -> rootDate k mod 2=1 -> k+5+j<P -> j<=P/2 -> (x<=AP P)%Z -> onStrip P j x -> r<4 -> (Z.of_N g<=64*p4 (Pnx P))%Z ->
 (let '(_,(_,n,T,_)):=cascade P j x in j=0 /\ lin3xw8b_num.room7 P (lin3xv7_num.restRung g (P+(P-n)) n T) r) ->
 lin3xs6_z_f10_guard.rOK mg -> lin3xs6_z_f10_guard.rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX x0 mg P y s ->
 exists o l e,lin3xu3_core.StepX x0 s o l e /\ lin3xs6_z_e714_reserve.margin (mg+1) (p4 (Pnx P)) lin3e93_sweep.K1 (1-x0) (y+2*P+6+x0) r e /\
  forall R,den (cascadeBack P j x g R) 0inf=o (den R 0inf).
Proof.
 intros P x X01 K Odd J J2 Cap On R4 Gu Rm R0 R1 Y Lim Fr. pose proof (lin3xv7_root.rung_facts k j K Odd J J2 Cap On) as Fa. fold P x in Fa.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). fold P in Rg,M4. pose proof (proj1 Rg) as Big.
 unfold cascadeBack. destruct (cascade P j x) as [ws [[[q n] T] v]]. destruct Fa as (Len & N & Q & All & Tk & T0 & Cb & C4 & _).
 destruct Rm as (J0 & Rs). replace (P+(P-n)) with q in Rs by (rewrite Q,J0;lia).
 unfold dropped,shortTape. assert (Lm:length (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v]))=S j) by (rewrite length_map,length_app;cbn [length];lia).
 destruct (List.map (fun m=>Z.to_N (m-2)) (List.app ws [v])) as [|m0 ms] eqn:Em;[discriminate|].
 replace (q+n+3) with (S (2*P+2-j)) by lia.
 exact (lin3xw8b_read.read_drop7 x0 mg P m0 ms (2*P+2-j) _ _ r y s X01 ltac:(lia) R0 R1 All Tk T0 ltac:(lia) ltac:(rewrite Lm;lia) Rs Y Lim Fr).
Qed.
Theorem rung0_read7 k y s : let P:=upperP k in 7<=k -> rootDate k mod 4=3 -> k+5<P -> (contact k<=AP P)%Z -> onStrip P 0 (contact k) -> lin3xw8b_num.rung_takes (upperP k) (restAt k) ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv7_root.casB k 0 X) 0inf=o (den X 0inf).
Proof.
 intros P K M J Cap On (w & Wh & CB & Eb) Y Lim Fr. fold P in Wh,CB,Eb. rewrite <-(N2Z.inj_mul 6) in Wh.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xv7_root.rung_facts k 0 K Odd ltac:(fold P;lia) ltac:(lia) Cap On) as Fa. fold P in Fa.
 unfold restAt in CB,Eb. fold P in CB,Eb. rewrite S3 in CB,Eb.
 destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 set (g1:=Z.to_N (Z.of_N g-4-shortCost q n T)) in *.
 destruct (lin3xw8b_read.read_coll7 1 9 P (Z.to_N (v-2)) (Z.to_N (shortToken q n T-2)) g1 gf w y s ltac:(lia) ltac:(pose proof (proj1 Rg);lia) M4 Ch
   ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Hm Tk T0 Wh CB Eb Pb Rb ltac:(lia) Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split.
 - unfold lin3xs6_z_i42_link.stateG. cbn [fst snd lin3f27_link.fK lin3h97_link.sH]. replace (y+(4*P+13)) with (y+4*P+13) by lia. exact Me.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. fold P. unfold cascadeBack. rewrite Ec. unfold dropped,shortTape. cbn [List.app List.map].
   replace (q+n+3) with (2*P+3) by lia. exact (D X).
Qed.
Theorem rung0_walk7 n0 z mm : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5<P -> (contact k<=AP P)%Z -> onStrip P 0 (contact k) ->
 lin3xw8b_num.rung_takes (upperP k) (restAt k) -> lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xv7_root.casR k 0 FV).
Proof.
 intros k P Kz P64 BigC M J Cap On Ce V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv7_root.walk_bottom n0 z mm (lin3xv7_root.casB k 0) FV (4*P+13) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (rung0_read7 k y s ltac:(lia) M J Cap On Ce Y Lim Fr).
Qed.
Theorem room0_read7 k y s : let P:=upperP k in 7<=k -> rootDate k mod 4=3 -> k+5<P -> (contact k<=AP P)%Z -> onStrip P 0 (contact k) ->
 lin3xw8b_num.room7 P (restAt k) 1 ->
 Pnx P+36<=y -> y+4*P+13<=limit P -> lin3ya8_z_xu3_core.frontX 1 9 P y s ->
 exists o l e,lin3i03_meter.StepM s o l e /\ lin3xs6_z_i42_link.stateG 10 (Pnx P) (FV,3) (y+(4*P+13)) e /\ forall X,den (lin3xv7_root.casB k 0 X) 0inf=o (den X 0inf).
Proof.
 intros P K M J Cap On Hr Y Lim Fr.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0). fold P in Rg,Ch,M4.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *. fold P in L,Pb,Rb,S3,Yb,Zb.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xv7_root.rung_facts k 0 K Odd ltac:(fold P;lia) ltac:(lia) Cap On) as Fa. fold P in Fa.
 assert (Rm:let '(_,(_,n,T,_)):=cascade P 0 (contact k) in 0=0 /\ lin3xw8b_num.room7 P (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { unfold restAt in Hr. fold P in Hr. rewrite S3 in Hr. destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _).
   unfold lin3xv7_num.restRung. replace (P+(P-n)) with q by lia. exact (conj eq_refl Hr). }
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z) .
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 destruct (rung_read7 1 9 k 0 g 1 y s ltac:(lia) K Odd ltac:(fold P;lia) ltac:(lia) Cap On ltac:(lia) Fu Rm ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Y Lim Fr) as (o1 & l1 & e1 & R1 & M1 & D1).
 fold P in M1. pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (9+1) P 0 (y+2*P+6+1) e1 gf ltac:(lia) ltac:(lia) L M4 Ch ltac:(lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3i03_meter.StepM_trans _ _ _ _ _ _ _ R1 (lin3xu3_core.itemX 1 _ _ _ It))|]. split.
 - replace (y+(4*P+13)) with (y+2*P+6+1+0+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. fold P. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem room0_walk7 n0 z mm : let k:=level (S n0) in let P:=upperP k in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> 2*(8*k+64)<=rootDate k -> rootDate k mod 4=3 -> k+5<P -> (contact k<=AP P)%Z -> onStrip P 0 (contact k) ->
 lin3xw8b_num.room7 P (restAt k) 1 -> lin3xs4_parts.Vis n0 mm -> lin3ya8_z_xt2_prod.WalkG n0 mm (lin3xv7_root.casR k 0 FV).
Proof.
 intros k P Kz P64 BigC M J Cap On Hr V.
 assert (Odd:rootDate k mod 2=1) by (pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia).
 apply (lin3xv7_root.walk_bottom n0 z mm (lin3xv7_root.casB k 0) FV (4*P+13) Kz P64 BigC Odd Cap ltac:(fold k P;lia));[|exact V].
 intros y s Y Lim Fr. exact (room0_read7 k y s ltac:(lia) M J Cap On Hr Y Lim Fr).
Qed.
Section Ok.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
(* rung 0 of the strip 399.9 X < 15 A <= 472 X: the root part when the rest holds the word with room, or when a rung of the KE ladder takes it *)
Theorem rung0_ok7 mm : lin3xs4_parts.Vis n0 mm -> C mod 4=3 -> (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*contact k))%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z ->
 lin3xw8b_num.room7 P (restAt k) 1 \/ lin3xw8b_num.rung_takes P (restAt k) -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros V M Lo Hi RC. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC.
 assert (Odd:C mod 2=1) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _). exists C,(lin3xv7_root.casR k 0 FV). split.
 - intros _. destruct RC as [R|R];[exact (room0_walk7 n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)|exact (rung0_walk7 n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)].
 - exact (lin3xv7_root.rung_law n0 0 FV K Odd J1 Cap On).
Qed.
End Ok.
