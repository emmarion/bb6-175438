(* lin3ya4_occ1, by hand (stage lin3ya4): THE OCCUPIED ROOT ABOVE 352/15 X READ AT EITHER DIGIT (lin3ya4_miss2.readX), the ladder of lin3xv7 and the collision cell of lin3xw8b.
   rung_three : C = 3 mod 4, any rung j with charge(lowered) <= 26.66 X: exit FV, growth 4P+13.     rung_one : C = 1 mod 4, any rung: exit F1, growth 2P+6+x.
   cell_room / cell_take : C = 3 mod 4, rung 0 in the collision cell: the rest holds the word with room (room7), or a rung of the KE ladder takes it (rung_takes): exit FV.
   edge_gap   : C = 3 mod 4, 15 A <= 352 X: the root's one gap, exit FE, growth 1.
   The line has the same at digit 1 (lin3xv7_three.rung_read_three, lin3xv7_root.rung_read_one, lin3xw8b_root.room0_read7 / rung0_read7, lin3xv7_slot.read_gap): they are the instances x = 1.
   No level cap; no level, no step bound. *)
From L3 Require lin3ya8_z_xu3_core lin3xu3_back lin3xu3_num lin3xv7_root lin3xv7_three lin3xv7_num lin3xw8b_num lin3xw8b_read lin3xw8b_root lin3xw8_root lin3xu3_core lin3xs6_z_e714_reserve lin3xs6_z_f10_guard lin3x05_guard lin3x05_one lin3e720_land lin3e722_place lin3e722_price lin3i24_root lin3e42_fast lin3f27_link lin3f23_bottom lin3e93_sweep lin3e105_skel lin3e668_law lin3e772_index lin3e38_lvl lin3e38_sz lin3e111_marg lin3e786_switch.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_inv lin3e668_law lin3e259_index lin3e257_measured lin3xv7_num.
From L3 Require Import lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya4_miss2.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut LpN lin3e504_hist.due upperP lin3xw8b_num.thinF.
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation margin := lin3xs6_z_e714_reserve.margin.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation rN := lin3e105_skel.rN.
Local Notation casB := lin3xv7_root.casB.
Lemma odd3 m : m mod 4=3 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Lemma odd1 m : m mod 4=1 -> m mod 2=1.
Proof. intro M. pose proof (Nat.div_mod_eq m 4). pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)). lia. Qed.
Section Kinds.
Variables (x k:nat) (mg:Z).
Local Notation P := (upperP k).
Hypothesis X01 : x<=1.
Hypothesis K : 7<=k.
Hypothesis R0 : rOK mg.
Hypothesis R1 : rOK (mg+1).
Hypothesis Cap : (contact k<=AP P)%Z.
Theorem rung_one j : rootDate k mod 4=1 -> k+5+j<P -> j<=P/2 -> onStrip P j (contact k) -> readX x mg k (casB k j) F1 (2*P+6+x).
Proof.
 intros M J J2 On y s Y Lim Fr. pose proof (odd1 _ M) as Odd.
 destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _).
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 3).
 { pose proof (lin3xv7_root.rung_facts k j K Odd J J2 Cap On) as Fa. destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
   exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4). }
 destruct (lin3xv7_root.rung_read x mg k j g 3 y s X01 K Odd J J2 Cap On ltac:(lia) Fu Rm R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - replace (y+(2*P+6+x)) with (y+2*P+6+x) by lia. exact Mg.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem rung_three j : rootDate k mod 4=3 -> k+5+j<P -> j<=P/2 -> onStrip P j (contact k) -> (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*scale P)%Z ->
 readX x mg k (casB k j) FV (4*P+13).
Proof.
 intros M J J2 On W y s Y Lim Fr. pose proof (odd3 _ M) as Odd.
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 pose proof (lin3xv7_root.rung_facts k j K Odd J J2 Cap On) as Fa.
 destruct (lin3xv7_num.lowered_band P j (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
   exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY W Sk St). }
 destruct (lin3xv7_root.rung_read x mg k j g 1 y s X01 K Odd J J2 Cap On ltac:(lia) Fu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P (1-x) (y+2*P+6+x) e1 gf ltac:(lia) ltac:(unfold lin3xs6_z_f10_guard.rOK in R1;lia) L M4 Ch ltac:(unfold Pnx in Y;lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - cbn [digit lin3f27_link.fK]. replace (1-(1-x)) with x in End by lia. replace (y+(4*P+13)) with (y+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
(* the collision cell, rung 0: the rest holds the word with room *)
Theorem cell_room : rootDate k mod 4=3 -> k+5<P -> onStrip P 0 (contact k) -> lin3xw8b_num.room7 P (lin3xw8_root.restAt k) 1 -> readX x mg k (casB k 0) FV (4*P+13).
Proof.
 intros M J On Hr y s Y Lim Fr. pose proof (odd3 _ M) as Odd.
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 pose proof (lin3xv7_root.rung_facts k 0 K Odd ltac:(lia) ltac:(lia) Cap On) as Fa.
 assert (Rm:let '(_,(_,n,T,_)):=cascade P 0 (contact k) in 0=0 /\ lin3xw8b_num.room7 P (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { unfold lin3xw8_root.restAt in Hr. cbv zeta in Hr. rewrite S3 in Hr. destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _).
   unfold lin3xv7_num.restRung. replace (P+(P-n)) with q by lia. exact (conj eq_refl Hr). }
 destruct (lin3xw8b_root.rung_read7 x mg k 0 g 1 y s X01 K Odd ltac:(lia) ltac:(lia) Cap On ltac:(lia) Fu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3ya8_z_xu3_core.lone_word (mg+1) P (1-x) (y+2*P+6+x) e1 gf ltac:(lia) ltac:(unfold lin3xs6_z_f10_guard.rOK in R1;lia) L M4 Ch ltac:(unfold Pnx in Y;lia) ltac:(lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - cbn [digit lin3f27_link.fK]. replace (1-(1-x)) with x in End by lia. replace (y+(4*P+13)) with (y+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
(* a rung of the KE ladder takes the rest *)
Theorem cell_take : rootDate k mod 4=3 -> k+5<P -> onStrip P 0 (contact k) -> lin3xw8b_num.rung_takes P (lin3xw8_root.restAt k) -> readX x mg k (casB k 0) FV (4*P+13).
Proof.
 intros M J On (w & Wh & CB & Eb) y s Y Lim Fr. pose proof (odd3 _ M) as Odd. rewrite <-(N2Z.inj_mul 6) in Wh.
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 pose proof (lin3xv7_root.rung_facts k 0 K Odd ltac:(lia) ltac:(lia) Cap On) as Fa.
 unfold lin3xw8_root.restAt in CB,Eb. cbv zeta in CB,Eb. rewrite S3 in CB,Eb.
 destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 set (g1:=Z.to_N (Z.of_N g-4-shortCost q n T)) in *.
 destruct (lin3xw8b_read.read_coll7 x mg P (Z.to_N (v-2)) (Z.to_N (shortToken q n T-2)) g1 gf w y s X01 ltac:(pose proof (proj1 Rg);lia) M4 Ch
   R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Y Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split.
 - cbn [digit lin3f27_link.fK]. replace (y+(4*P+13)) with (y+4*P+13) by lia. exact Me.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. unfold cascadeBack. rewrite Ec. unfold dropped,shortTape. cbn [List.app List.map].
   replace (q+n+3) with (2*P+3) by lia. exact (D X).
Qed.
End Kinds.
