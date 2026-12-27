(* 21 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e103_to_xv8_ftr e105_to_e107_skel e105_to_e707_train e110_to_h08_path e111_to_e612_bound e12_to_e17_bval
 e131_to_f44_vnil e17_to_f74_low e184_to_e227_upper e202_to_i05_turn e20_to_ex5_tie e232_to_e493_land e239_to_e506_start e246_to_i25_sizes
 e259_to_i38_budget e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e289_to_f80_f31_ten e307_to_xi2_seed e309_factors_to_numbers e30_to_e40_chk
 e318_to_e675_turn e331_pack_to_pack e343_to_e695_law e38_to_e772_index e39_to_e365_tight e39_to_w08_pow e437_to_e566_core e445_to_i49_final
 e448_to_f23_slots e450_to_xi2_site e477_to_f03_head e491_to_e706_join e499_to_e512_hit e516_to_e715_compare e549_to_i12_two e565_to_exv_law
 e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e674_to_i47_put e678_to_e716_rear e679_to_e695_base e697_to_e698_second e697_to_h22_four
 e708_to_x04_series e713_to_e722_cap e714_to_x04_gap e715_to_v19_ctwo e724_to_f80_f23_bottom e725_space_to_space e732_to_v12_mid e734_to_x03_tape
 e735_to_xv5_poly e736_to_x05_slot e742_to_v05_band e74_to_e196_spill e756_to_i22_rear e764_to_xy4_read e766_to_xt2_walk e772_to_xu8_three
 e774_to_xf2_cut e774_to_xy4_slot2 e775_law_to_law e775_to_xu2_fall e786_to_v10_fold e83_to_e89_tokj e84_to_e714_step ex1_to_ya1_cond ex4_to_xf1_pass
 ex7_to_ex7_pow ex7_to_xu3_back ex7_to_ya4_car2 exd_to_xx0_root exi_to_exk_root exk_to_ya6_k3 exv_to_xy0_read exv_to_yb1_paid exw_to_xz3_num
 f02_to_zq_fold f14_to_v07_marg f14_to_v16_word f17_to_h93_rows f29_to_v23_size f56_to_xe5_cut i03_to_zf0_contact i04_to_v06_grow i04_to_w08_occ
 i12_to_w12_guards i24_to_x05_three v15_to_x01_empty v18_to_w43_level v18_to_xf4_cut v19_to_w37_seed v23_to_x04_dec w12_to_w14_rootg w14_to_w14_head
 w14_to_x04_exits w14_to_xf5_mark w22_to_xh1_guard w24_to_xs9_two w41_to_xt3_two w41_to_xt7_root x04_to_zg_exit x11_to_xt2_root x11_to_xv9_layers
 x11_to_xx1_num x48_to_xt6_reg xd0_to_zg_restnum xf1_to_xz3_deep xi2_to_xt2_prod xi2_to_xu0_walk xq3_to_ya4_car3 xs7_to_xw4_visit xv4_to_ya4_high0
 xv5_to_ya6_two xv7_to_ya4_miss1 xv7_to_ya6_class xv9_to_xw4b_read xv9_to_xx3_high xw1_to_xx7_cover xw5_to_ya5_stops xw8b_to_yb1_rest3
 xw9_eight_to_top xx3_to_xz3_train xx3_to_xz4_read xx7_to_xy4_state xy4_to_zh5_dates xy6_to_ze2_read ya6_one_to_three.
From L3 Require lin3zg_head.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rM := lin3xu0_row.rM.

Module lin3ya4_late.
(* The child's occupied root at C = 3 mod 4 over any row two, paid or not. At this root the child reads row two one call later (secondOut k (S C)), so
   row two has one turn more, at the date S finalCall C.
   TwoLate : what row two has to give there; Rewind : t turns of row two from its first date u, with the exact counter; late_gone : one turn more when
   marker 0 is gone; late_two : TwoLate from Rewind and a slot; then the head from the stop, the root slot and TwoLate. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper
 lin3e437_six lin3e554_source lin3e573_order lin3e594_prefix lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_drop lin3e699_guard
 lin3e714_train lin3e716_iter lin3e716_rear lin3e718_object lin3e725_tag lin3e729_slots lin3e786_switch lin3e787_stop lin3f27_link lin3f10_guard
 lin3f17_row lin3e93_sweep.
Local Opaque rootDate valueAt wideMarker horizonX initialUpper upperP lastTurn p4 passGaps tollL.
Local Notation finalK k := (finalCall (rootDate k)).
Definition TwoLate n (mg3:Z) fr3 : Prop :=
 let k:=level n in let P:=upperP k in rOK mg3 /\
 forall U y e,4*P+45<=y<=limit P+P+2 -> frontAt 21 (Pnx P) FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt mg3 (Pnx (Pnx P)) fr3 y' e' /\ y+P+3<=y'<=y+lin3xt3_two.twoGrow k+(Pnx P+3) /\
  den (secondOut k (S (rootDate k)) U) 0inf=obj (den U 0inf).
(* t turns from the first date u; g is spare room *)
Definition Rewind k u t g : Prop := let d:=secondD k in let r:=initialUpper k in let P2:=Pnx (upperP k) in
 forall w s,64<=w -> w+t*(P2+3)+u/2+2+g<=limit P2 -> rowAt 21 P2 false w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\ (frontAt 21 P2 FE y e \/ frontAt 21 P2 FV (S y) e) /\
  y+savedCount d r u (u/2) t=w+t*(P2+3)+u/2 /\ forall B,den (rearAfter d r u (u/2) t B) 0inf=obj (den B 0inf).
Section Row.
Variable (k:nat).
Hypothesis K : 7<=k.
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation P2 := (Pnx (upperP k)).
Lemma wide_p2 : 128<=P2 /\ 976<=upperP k.
Proof. pose proof (proj1 (regPL k 1 ltac:(lia))) as F. change (976<=upperP k) in F. split;[unfold Pnx;lia|exact F]. Qed.
Theorem rewind_row u t : horizonX k<=u -> 1<=t -> lin3f80_f26_generic.row_guards d r u (u/2) t -> Rewind k u t 0.
Proof.
 intros X T G. unfold Rewind. cbv zeta. intros w s Q L A. pose proof (proj1 wide_p2) as P8.
 destruct (lin3f80_f26_generic.row_rewind_c d r (horizonX k) P8 (lin3e695_line.second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))
   (fun a y=>lin3e726_paid.second_paid_end k a y K) (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K)
   21 u (u/2) t ltac:(lia) X G false w s Q ltac:(change (dP d) with P2;lia) A) as (o & l & e & y & Run & M & Y & D).
 destruct t as [|t];[inversion T|]. exists o,l,e,y. split;[exact Run|]. split;[left;exact M|]. split;[change (dP d) with P2 in Y;lia|exact D].
Qed.
(* the same when the first turn starts from a full counter (a paid row two whose first marker is x/2) *)
Theorem rewind_layers u t : horizonX k<=u -> lin3w24_tight.layersOK d r u (u/2) (S t) -> Rewind k u (S (S t)) 0.
Proof.
 intros X (H & Hm & Keep & Fit & Sw). unfold Rewind. cbv zeta. intros w s Q L A. pose proof (proj1 wide_p2) as P8. set (h:=wideMarker d r u) in *.
 pose proof (lin3w24_tight.guards_saved d r P8 _ _ _ Sw) as Sv. rewrite Nat.mul_succ_l in L.
 destruct (lin3f80_f26_generic.row_rewind_c d r (horizonX k) P8 (lin3e695_line.second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))
   (fun a y=>lin3e726_paid.second_paid_end k a y K) (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K)
   21 (S u) h (S t) ltac:(lia) ltac:(lia) Sw false w s Q ltac:(change (dP d) with P2;lia) A) as (o1 & l1 & e1 & y1 & Run1 & Rw & Y & I1).
 change (dP d) with P2 in Rw,Y. cbv iota in Rw,Y.
 destruct (lin3w24_tight.row_last d r (horizonX k) P8 (lin3e695_line.second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))
   (fun a y=>lin3e726_paid.second_paid_end k a y K) (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K)
   21 u (u/2) y1 e1 ltac:(lia) X H Keep Fit ltac:(lia) ltac:(change (dP d) with P2;fold h;lia) Rw) as (o2 & l2 & e2 & Run2 & End & I2).
 change (dP d) with P2 in End. fold h in End.
 exists (fun x=>o1 (o2 x)),(l1+l2),e2,(y1+P2+3+(u/2-h)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split.
 - rewrite (lin3w14_rewind.saved_shift d r u (u/2) (S t)). fold h. rewrite Nat.mul_succ_l. lia.
 - intro B. rewrite lin3w14_rewind.rear_shift. fold h. rewrite I1,I2. reflexivity.
Qed.
(* One turn more, marker 0 gone *)
Theorem late_gone u t g h : horizonX k<=u -> 1<=t -> u+t=h -> 5<=h -> 1<=u -> Rewind k u t g -> lin3e663_drift.forced d r u -> lin3e695_turn.markedFrom d r u -> lin3f56_lean.clearOK d r u -> lin3exv_edge.spentMark d r h -> Rewind k u (S t) (g+h).
Proof.
 intros X T1 Eh H5 U1 Rw Fo Mk Cl (Ov & C64 & A0 & A1). pose proof (proj1 wide_p2) as P8.
 pose proof (lin3xu0_row.row_is k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as R. change (lin3xu0_row.rD k 0) with d in R. change (lin3xu0_row.rR k 0) with r in R.
 destruct (lin3xi2_gone.ap_room k 0 d r (PeanoNat.Nat.lt_le_incl _ _ K) R) as (Ar & Au). pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl.
 pose proof (lin3xu0_row.row_rapid k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia)) as Rp. change (lin3xu0_row.rD k 0) with d in Rp.
 assert (Z0:wideMarker d r h=0) by exact (lin3x92_cap.marker_gone d r h Ov).
 assert (Two:1<wideMarker d r (h-1)) by (apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h-1) 2 2);(clear - H5;lia)|(clear - A0 Ar;lia)|(clear - A1 Ar;lia)]).
 pose proof (emitted_tags d r (h-1) Pl) as Tg. replace (S (h-1)) with h in Tg by lia.
 assert (Sv:savedCount d r u (u/2) t=wideMarker d r (h-1)) by (destruct t as [|a];[inversion T1|];cbn [savedCount];f_equal;lia).
 pose proof (lin3e716_turn.digits_from d r 1 u (proj1 Pl) eq_refl Mk Fo h ltac:(lia)) as Dg.
 assert (Zh:wideMarker d r (h-1)<=h).
 { destruct (lin3e664_prefix.usable d r (h-1) (proj1 Pl)) as (Wm & _). pose proof (Nat.Div0.mul_div_le (h-1) 2). lia. }
 unfold Rewind. cbv zeta. intros w s Q L A. rewrite Nat.mul_succ_l in L.
 set (zz:=wideMarker d r (h-1)) in *.
 destruct (lin3xf5_read.gone_zeroL d r (horizonX k) 21 false h zz w 3 s ltac:(clear;lia) P8 (lin3e695_line.second_lined k (PeanoNat.Nat.lt_le_incl _ _ K))
   (fun a y K'=>lin3e726_paid.second_lean_middle k a y K' K) (fun a y=>lin3e726_lean.second_lean_end k a y K) ltac:(clear - Eh T1 X;lia) Z0 Two Tg Dg Q ltac:(change (dP d) with P2;(clear - L P8 T1 Zh zz;lia)) Ov) as (o1 & l1 & e1 & Run1 & M1 & D1).
 { intro Tl. refine (lin3x92_scan.zero_fee d r u h _ Pl Cl ltac:(clear - Eh P8 T1;lia) ltac:(clear - H5;lia) _ Z0 Tl _);[change (dP d) with P2;(clear - H5 L P8 T1;lia)|].
   assert (T0:(0<=tollL (dP d))%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
   rewrite p4_eq. lia. }
 { exact A. }
 change (dP d) with P2 in M1. cbv iota in M1.
 destruct (Rw (w+P2+3+zz+0) e1 ltac:(clear - P8 Q Two zz;lia) ltac:(clear - L Zh zz;lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
 rewrite Sv in Y. exists (fun x=>o1 (o2 x)),(l1+l2),e2,y. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact M2|]. split.
 - cbn [savedCount]. rewrite Eh,Z0,Nat.mul_succ_l. lia.
 - intro B. cbn [rearAfter]. rewrite Eh,Sv,D1,D2. reflexivity.
Qed.
End Row.
Local Opaque rearAfter.
Lemma final_room n z : let k:=level n in k=z+7 -> finalCall (S (rootDate k))<=P0K k /\ rootDate k+4<=lastTurn k /\ rootDate k<=P0K k /\ 976<=upperP k /\ upperP k=8*P0K k+16.
Proof.
 intros k Kz. assert (K:7<=k) by lia. pose proof (proj2 (wide_p2 k K)) as F. pose proof (lin3xv1_margin.root_margin4 k ltac:(lia)) as M. cbv zeta in M. pose proof (lin3f16_older.last_small k) as L.
 assert (Mc:finalCall (S (rootDate k))<=S (rootDate k)) by (unfold finalCall;pose proof (Nat.Div0.mul_div_le (S (rootDate k)-12) 4);lia).
 split;[lia|]. split;[lia|]. split;[lia|]. split;[exact F|].
Local Transparent upperP.
unfold upperP,Pnx,PK.
Local Opaque upperP.
lia.
Qed.
(* Row two one call later, from its first date u (x or S x) and its slot v *)
Theorem late_two n z u v g : let k:=level n in let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let h:=S (finalK k) in
 k=z+7 -> 12<=rootDate k -> rootDate k mod 4=3 -> x<=u -> u<=S x -> u+2<=h -> g<=h -> Rewind k u (S (h-u)) g -> lin3w24_slot.slotOK (Pnx (upperP k)) v ->
 (forall U,den (secondOut k (S (rootDate k)) U) 0inf=den (rowRuns d r u (S h) v U) 0inf) -> TwoLate n (21+botMg v)%Z (botFront FE v).
Proof.
 intros k d r x h Kz C12 M Xu Ux Uh Gh Rw Sl Out. assert (K:7<=k) by lia. destruct (final_room n z Kz) as (Fc & _ & _ & F976 & EP). fold k in Fc,F976,EP.
 rewrite (lin3x05_slot.final_next (rootDate k) C12 M) in Fc. fold h in Fc. set (P:=upperP k) in *.
 assert (P8:128<=Pnx P) by (unfold Pnx;lia). assert (R1:rOK 21) by (unfold rOK;lia). assert (R2:rOK (21+2)) by (unfold rOK;lia).
 unfold TwoLate. cbv zeta. fold k P. split;[pose proof (lin3f27_fold.botMg_bound v);unfold rOK;lia|]. intros U y e (Y1 & Y2) A.
 pose proof (plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. fold d r in Pl.
 destruct (emitted_tags d r h Pl) as (Len & Tg). destruct (lin3e664_prefix.usable d r h (proj1 Pl)) as (Wm & _). pose proof (Nat.Div0.mul_div_le h 2) as Hm.
 set (c:=wideMarker d r h) in *. change (dP d) with (Pnx P) in Tg.
 pose proof (Nat.Div0.mul_div_le u 2) as Hu.
 assert (Big:Pnx P+P+2+limit P+4*h*(Pnx P+3)+20*Pnx P<=limit (Pnx P)).
 { assert (H8:8*h<=P) by lia. pose proof (Nat.mul_le_mono_r _ _ (4*P+11) H8) as H9. pose proof (Nat.mul_le_mono_r _ _ P F976) as H10. clear -H9 H10 F976 H8. unfold limit,Pnx. rewrite ?Nat.pow_2_r. lia. }
 assert (Tm:S (h-u)*(Pnx P+3)<=S h*(Pnx P+3)) by (apply Nat.mul_le_mono_r;clear;lia).
 destruct (gaps_front 21 (Pnx P) FE _ y e ltac:(clear;lia) P8 Tg ltac:(clear - F976 P Uh Y1 h;lia) ltac:(rewrite Len;(clear - Big Hm P P8 Tm Uh Wm Y2 c h;lia)) A) as (e1 & E1 & M1). rewrite Len in M1. change (afterGaps FE c) with FE in M1.
 pose proof (gapAdj_le FE c) as Adj.
 pose proof (lin3f79_base.vtrainC_okL _ _ _ E1) as Run1.
 destruct (Rw (y+c-gapAdj FE c) e1 ltac:(clear - Adj F976 P Uh Y1 c h;lia) ltac:(change (upperP (level n)) with P;fold k;change (upperP k) with P;(clear - Adj Big F976 Gh Hm Hu P P8 Tm Uh Wm Y1 Y2 c h k;lia)) M1) as (o2 & l2 & e2 & y2 & Run2 & M2 & Y & D2).
 fold k d r in Y,D2. change (upperP k) with P in M2,Y.
 assert (Sc:savedCount d r u (u/2) (S (h-u))=c) by (unfold c;cbn [savedCount];f_equal;lia). rewrite Sc in Y.
 assert (Y3:y2+gapAdj FE c=y+S (h-u)*(Pnx P+3)+u/2) by (clear - Adj F976 P Uh Y Y1 c h;lia).
 assert (T3:3*(Pnx P+3)<=S (h-u)*(Pnx P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Sd:exists o l e3 q',lin3f79_base.StepOKL e2 o l e3 /\ frontAt (21+botMg v) (Pnx (Pnx P)) (botFront FE v) q' e3 /\ y2<=q'<=y2+3*Pnx P+9 /\ forall T,den (slotRuns (Pnx P) v T) 0inf=o (den T 0inf)).
 { assert (Q1:Z.to_nat (21-536870912)+(Pnx (Pnx P)+36)<=y2) by (change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);assert (PP:Pnx P=4*P+8) by (unfold Pnx;clear;lia);clear -PP Y3 T3 Adj Y1;lia). assert (Q2:y2+3*Pnx P+12<=limit (Pnx P)) by lia.
   destruct M2 as [M2|M2];[exact (lin3w24_slot.slot_from_E 21 (Pnx P) v y2 e2 R1 R2 P8 Sl Q1 Q2 M2)|exact (lin3w24_slot.slot_from_V 21 (Pnx P) v y2 e2 R1 R2 P8 Sl Q1 Q2 M2)]. }
 destruct Sd as (o3 & l3 & e3 & q3 & Run3 & M3 & W3 & D3).
 do 2 eexists. exists e3,q3. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|]. split;[exact M3|]. split.
 - split;[clear -Y3 T3 W3 Adj;unfold Pnx in *;lia|]. unfold lin3xt3_two.twoGrow. cbv zeta. fold k x P.
   assert (T4:S (h-u)*(Pnx P+3)+u/2<=S (finalK k-x)*(Pnx P+3)+x/2+(Pnx P+3)).
   { destruct (Nat.eq_dec u x) as [->|N].
     - replace (h-x) with (S (finalK k-x)) by (unfold h;(clear - Adj F976 P P8 Uh Y Y1 Y3 c h k x;lia)). rewrite (Nat.mul_succ_l (S (finalK k-x))). clear - P k x;lia.
     - assert (Eu:u=S x) by lia. rewrite Eu. replace (h-S x) with (finalK k-x) by (unfold h;(clear - Adj Eu F976 N P P8 Uh Xu Y Y1 Y3 c h k x;lia)).
       assert (S x/2<=x/2+1) by (change (S x) with (1+x);pose proof (Nat.div_mod_eq (1+x) 2);pose proof (Nat.div_mod_eq x 2);pose proof (Nat.mod_upper_bound (1+x) 2 ltac:(clear;lia));pose proof (Nat.mod_upper_bound x 2 ltac:(clear;lia));(clear - Adj F976 H H0 H2 N P Uh Xu Y Y1 Y3 c h x;lia)). lia. }
   clear -T4 Y3 W3. lia.
 - rewrite Out. unfold rowRuns,lin3e766_roll.afterPasses. replace (S h-u) with (S (h-u)) by lia. rewrite Sc,trailRuns_den,lin3e331_unit.markers,D2. change (dP d) with (Pnx P). rewrite D3. reflexivity.
Qed.
(* The head over it *)
Import lin3e705_end lin3v19_hbot.
End lin3ya4_late.

Module lin3ya4_miss0.
(* The root row behind a missing root (AP < contact < toll), C of either parity.
   missing : the band of the contact. sweep_left : lin3ya4_rear0.RootSweep at date C+1 with the marker of date C, C odd or even (even C: gap_even). *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e699_guard.
Local Open Scope Z_scope.
Theorem gap_even k : (7<=k)%nat -> 64<=lin3e83_law.pK k -> (lin3e671_law.rootDate k mod 2=0)%nat ->
 (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lin3e671_law.rootDate k))+2<=lin3e259_index.markerAt 2 (lin3e671_law.rootDate k))%nat.
Proof.
 intros K P Ev. destruct (lin3exg_class.rwinx_exists k (PeanoNat.Nat.lt_le_incl _ _ K)) as (a & ev & A2 & W).
 destruct (lin3exg_class.a_range k a ev (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) W) as (R1 & _).
 pose proof (lin3exg_class.date_of_window k a ev (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) W) as Dt.
 destruct ev; cycle 1.
 { exfalso. rewrite Dt in Ev. replace (Z.to_nat (2*a+1)) with (1+Z.to_nat a*2)%nat in Ev by lia. rewrite Nat.Div0.mod_add in Ev. discriminate. }
 assert (Dn:lin3e671_law.rootDate k=(2*Z.to_nat a)%nat) by (rewrite Dt;lia).
 assert (H:lin3e27_geo.lam2*2^35*lin3e309_factors.base_power k<=lin3e555_order.gainAt lin3e27_geo.lam2 (S (lin3e671_law.rootDate k)) (Z.to_nat (a-2))*(lin3i20_start.cL20*4096*lin3e83_law.Yq k 20 5)).
 { rewrite (lin3ex7_c_y03_gap.gain_ev lin3e27_geo.lam2 (S (lin3e671_law.rootDate k)) (a-2) 5 ltac:(rewrite Dn;lia) ltac:(lia) ltac:(lia)).
   unfold lin3exg_class.rwinx in W. unfold lin3exf_root.XR in W. unfold lin3e309_factors.base_power.
   set (Y:=lin3e83_law.Yq k 20 5) in *. set (AA:=2^lin3e83_law.pK k) in *.
   assert (Y0:0<Y) by (unfold Y;rewrite lin3exd_stop.Yq_closed;pose proof (Z.pow_pos_nonneg 4 (Z.of_nat k) ltac:(clear;lia) ltac:(clear - K;lia));(clear - A2 Dn Dt K P R1;lia)).
   assert (Pe:lin3e697_power.paired^a=lin3e697_power.paired^(a-2)*(lin3e27_geo.muL lin3e27_geo.lam2*lin3e27_geo.lam2)^2) by (replace a with (a-2+2) at 1 by (clear;lia);rewrite Z.pow_add_r by (clear - A2;lia);reflexivity).
   rewrite Pe in W. destruct W as (W & _). pose proof lin3xv2_kid.const_ok as Co.
   change ((lin3e27_geo.muL lin3e27_geo.lam2*lin3e27_geo.lam2)^(a-2)) with (lin3e697_power.paired^(a-2)).
   set (g:=lin3e697_power.paired^(a-2)) in *. assert (G0:0<=g) by (unfold g;apply Z.pow_nonneg;vm_compute;discriminate).
   set (mu:=lin3e27_geo.muL lin3e27_geo.lam2) in *. set (l:=lin3e27_geo.lam2) in *. set (E:=lin3exg_edge.Ex) in *. set (c:=lin3i20_start.cL20*4096) in *.
   assert (L1:0<68317413375*2^32) by reflexivity. assert (Lp:0<l) by reflexivity.
   assert (gY:0<=g*Y) by (apply Z.mul_nonneg_nonneg;(clear - G0 Y Y0 g;lia)).
   apply (Z.mul_le_mono_pos_l _ _ (68317413375*2^32) L1).
   assert (S1:68317413375*2^32*(l*2^35*AA)=l*2^35*(68317413375*2^32*AA)) by ring.
   assert (S2:l*2^35*(68317413375*2^32*AA)<=l*2^35*(4*E*(g*(mu*l)^2*Y))) by (apply Z.mul_le_mono_nonneg_l;[(clear - A2 Dn Dt K L1 Lp P Pe R1 Y Y0 g l mu; lia)|apply Z.lt_le_incl;exact W]).
   assert (S3:l*2^35*(4*E*(g*(mu*l)^2*Y))=(2^37*mu^2*E)*(l^3*(g*Y))) by ring.
   assert (S4:(2^37*mu^2*E)*(l^3*(g*Y))<=(68317413375*2^32*l^2*c)*(l^3*(g*Y))) by (apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;[(clear - A2 Lp P l; lia)|exact gY]|exact Co]).
   assert (S5:(68317413375*2^32*l^2*c)*(l^3*(g*Y))=68317413375*2^32*(g*l^5*(c*Y))) by ring.
   rewrite S1. rewrite <-S5. rewrite S3 in S2. exact (Z.le_trans _ _ _ S2 S4). }
 assert (Mk:lin3e259_index.markerAt 2 (lin3e671_law.rootDate k)=Z.to_nat a).
 { destruct (lin3xt2_layers.even_mark _ Ev) as (M & _ & E2). lia. }
 assert (J:(Z.to_nat (a-2)<=S (lin3e671_law.rootDate k)/2)%nat) by (destruct (lin3xt2_layers.even_mark _ Ev) as (_ & M & E2);lia).
 pose proof (lin3w14_rootg.over_ap k (S (lin3e671_law.rootDate k)) (Z.to_nat (a-2)) K P ltac:(lia) H) as V.
 destruct (lin3e663_drift.reached_bar (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0%nat) (S (lin3e671_law.rootDate k)) (Z.to_nat (a-2)) J V) as [_ W2].
 rewrite Mk. lia.
Qed.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation run := lin3b2_rle.run.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Definition missing k : Prop := (AP (upperP k)<contact k<tollL (upperP k))%Z.
(* The root row can be swept back from date C+1. *)

Theorem sweep_left k : 7<=k -> (64<=pK k)%Z -> missing k -> lin3ya4_rear0.RootSweep k (S (rootDate k)) (mk2 (rootDate k)).
Proof.
 intros K Pk Ms. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm. destruct (Nat.eq_dec (rootDate k mod 2) 1) as [O|O].
 - rewrite <-(lin3x05_slot.mark_odd _ O). exact (lin3ya4_rear0.sweep_miss k K Lm O (lin3xv9_walk.last_kept k (PeanoNat.Nat.lt_le_incl _ _ K) O Ms) (lin3xv2_kid.occ_gap_always k K Pk O)).
 - assert (Ev:rootDate k mod 2=0) by (pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia). clear O.
   pose proof (gap_even k K Pk Ev) as Gap. set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=lowD k 3) in *. set (r:=due k 0) in *.
   pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F. pose proof (lin3xt2_site.next_any k C (PeanoNat.Nat.lt_le_incl _ _ K) F) as Ready. cbv zeta in Ready. fold d r in Ready.
   pose proof (lin3e696_room.room_past k C (PeanoNat.Nat.lt_le_incl _ _ K) F) as Rm. pose proof (proj1 (lin3e699_bound.turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as Ts. fold q in Ts.
   pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
   assert (Cq:S C<q) by lia. destruct (lin3xt2_layers.even_mark C Ev) as (Mh & _ & E2).
   assert (Pr:(AP (upperP k)<lin3e573_order.valueAt d r C (C/2)<tollL (upperP k))%Z).
   { unfold missing,lin3x05_guard.contact in Ms. fold C d r in Ms. rewrite Mh in Ms. exact Ms. }
   destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
   assert (Sw:forall Q,S C<Q -> 0<wideMarker d r Q -> lin3e719_rewind.sweepable k (S C) (mk2 C) (S (Q-S C))).
   { intros Q Hq Hw a J. cbv zeta. fold d r. destruct (lin3xt2_layers.even_layers k Q (PeanoNat.Nat.lt_le_incl _ _ K) Hq Hw Ev Pr a J) as (Pos & Keep & Fit & _). fold C d r in Pos,Keep,Fit.
     split;[exact Pos|]. split;[|split;[exact Keep|exact Fit]]. destruct a as [|a];cbn [lin3e716_iter.savedCount].
     - rewrite Nat.add_0_r. exact Gap.
     - destruct (Ready a) as (_ & _ & Fo & _).
       pose proof (proj2 (lin3e663_drift.next_bar d r (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
       change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof Pos as Z. rewrite (Nat.add_succ_r (S C) a) in Z |- *. lia. }
   split;[fold C;lia|]. split;[exact Cq|]. split;[lia|]. split;[exact (Sw q Cq Lm)|]. fold q d r. intro Ln. exact (Sw (S q) ltac:(lia) Ln).
Qed.
Section WidthS.
(* the rear of the root row over B at date C+1 with the marker of date C *)
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
Definition leftTail (BU:list run->list run) n (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop := fun U => TD (lin3xt2_site.leanRearR (level n) (BU U)).
End WidthS.
End lin3ya4_miss0.

Module lin3ya4_occ0.
(* The child behind an occupied root of any price up to AP, C odd.
   sweep_occ : lin3ya4_rear0.RootSweep at date C+1 with the marker of date C. site_any : the child's site from a root law with row two at any call.
   gap_read, head_edge : the root whose rear is one gap with exit front FE and which walks row two once more (C = 3 mod 4, date C+1, 15 A <= 352 X): row
   two is read one call later (lin3ya4_late.TwoLate). *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e223_place lin3e20_zone lin3e35_kap lin3e699_guard.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation pK := lin3e83_law.pK.
Local Notation contact := lin3x05_guard.contact.
Local Notation limit := lin3e714_train.limit.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation lowD := lin3e257_measured.lowD.
Local Notation due := lin3e504_hist.due.
Local Notation run := lin3b2_rle.run.
Local Notation AP := lin3e9_unit.AP.
Local Notation RootSweep := lin3ya4_rear0.RootSweep.
Local Opaque lin3e35_kap.P0K.
Theorem sweep_occ k : 7<=k -> (64<=pK k)%Z -> rootDate k mod 2=1 -> (contact k<=AP (upperP k))%Z -> RootSweep k (S (rootDate k)) (mk2 (rootDate k)).
Proof.
 intros K Pk Odd Cap. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm. set (C:=rootDate k) in *. set (q:=lastTurn k) in *. set (d:=lowD k 3) in *. set (r:=due k 0) in *.
 destruct (lin3x05_child.occ_sweep k K Lm Odd Cap (lin3xv2_kid.occ_gap_always k K Pk Odd)) as (Cq & Mb & Sw). fold C d r q in Cq,Mb,Sw. rewrite <-(lin3x05_slot.mark_odd _ Odd).
 split;[fold C;lia|]. split;[exact Cq|]. split;[exact Mb|]. split;[exact Sw|]. fold q d r. intro Ln.
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 pose proof (lin3x05_site.occ_next k C (PeanoNat.Nat.lt_le_incl _ _ K) F Odd) as Ready. cbv zeta in Ready. fold d r in Ready.
 destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A]. fold d r in V.
 replace (S q-S C) with (S (q-S C)) by (clear - C Cq q;lia).
 intros a J. destruct (Nat.eq_dec a (S (q-S C))) as [E|E];[|exact (Sw a ltac:(lia))].
 subst a. pose proof (Ready (S (q-S C))) as Kp. cbv zeta. fold d r. cbn [lin3e716_iter.savedCount] in *.
 replace (S C+S (q-S C)) with (S q) in * by lia. replace (S C+(q-S C)) with q in * by lia.
 split;[exact Ln|]. split;[|split;[exact Kp|exact (lin3e718_law.previous_valid k q (PeanoNat.Nat.lt_le_incl _ _ K))]].
 destruct (Ready (q-S C)) as (_ & _ & Fo & _). replace (S C+(q-S C)) with q in Fo by lia.
 pose proof (proj2 (lin3e663_drift.next_bar d r q 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
 change (lin3e663_rate.retreat 0) with 17 in Dn. lia.
Qed.
Section WidthS.
(* the entry, a root law read with row two at any call Cr *)
Local Notation none := lin3ya4_prop.none.
Local Notation leftTail := lin3ya4_miss0.leftTail.
Local Opaque lin3e223_place.upperP rootDate lastTurn PK.
Theorem site_any (B:list run->list run) f Cr n0 TD : let n:=S n0 in let k:=level n in 7<=k -> lin3e786_test.secondOK k=true ->
 lin3xt2_prod.RootLawG n0 Cr (lin3xt2_prod.mkG (S (rootDate k)) (mk2 (rootDate k)) B f) -> lin3ya4_rear0.RearLaw n TD ->
 lin3ya4_gen.SiteG n (leftTail (fun U=>B (lin3e786_switch.secondOut k Cr U)) n TD).
Proof.
 intros n k K S2 Ro Law U c Bt. destruct (lin3e786_fields.to_root n U c (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 (lin3e786_test.second_decides k (PeanoNat.Nat.lt_le_incl _ _ K)) S2) Bt) as (root & P & At).
 destruct (Ro U root At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ P Go) Run) End).
Qed.
(* one gap at the end of the root row, front FE on both sides *)
Definition gapF (BU:list run->list run) k : Prop := let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> lin3f27_link.frontAt 19 P lin3f27_link.FE y e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ lin3f27_link.frontAt 21 (Pnx P) lin3f27_link.FE (S y) e' /\
  den (BU U) 0inf=obj (den (lin3e786_switch.secondOut k (S (rootDate k)) U) 0inf).
Theorem head_edge (BU:list run->list run) n0 z TD hh cb mg3 fr3 : let n:=S n0 in let k:=level n in let C:=rootDate k in let P:=upperP k in
 k=z+7 -> 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> gapF BU k -> 12<=C -> C+4<=lastTurn k ->
 lin3ya4_late.TwoLate n mg3 fr3 -> lin3w37_chain.childHeadX none none n (leftTail BU n TD) hh (6*P+18) cb mg3 fr3.
Proof.
 cbv zeta. intros Kz C0 Pass Bot L12 Cq3 (R3 & Two). apply lin3zg_head.head_none. assert (EQ:Pnx (upperP (level (S n0)))=4*upperP (level (S n0))+8) by (unfold Pnx;lia).
 refine (lin3zg_head.head_two n0 z Kz _ _ (upperP (level (S n0))+3) 1 1 (upperP (level (S n0))+3) (lin3xt3_two.twoGrow (level (S n0))+(Pnx (upperP (level (S n0)))+3)) 0 BU (lin3e786_switch.secondOut (level (S n0)) (S (rootDate (level (S n0))))) lin3f27_link.FE mg3 fr3 TD hh cb (or_intror (conj eq_refl eq_refl)) C0 Pass Cq3 _ R3 _ ltac:(clear;lia) _).
 - intros U y e Y Yh H. destruct (Bot U y e Y Yh H) as (o & l & e' & Run & M & D). exists o,l,e',(S y). split;[exact Run|]. split;[exact M|]. split;[clear;lia|exact D].
 - intros U y e Y Yh H. cbv zeta in Two. destruct (Two U y e ltac:(clear -Y Yh EQ;lia) H) as (o & l & e' & y' & Run & M & W & D). exists o,l,e',y'. split;[exact Run|]. split;[exact M|]. split;[clear -W;lia|exact D].
 - unfold lin3xt3_two.twoGrow. cbv zeta. clear -EQ. lia.
Qed.
End WidthS.
(* The bottom of the root that walks row two once more: C = 3 mod 4, slots of date C+1. *)
Definition edgeB k : list run->list run := lin3e729_slots.slotRuns (upperP k) (lin3e720_land.slots k (S (rootDate k))).
Theorem gap_read k : 7<=k -> rootDate k mod 4=3 -> (0<=contact k)%Z -> (contact k mod 4=3)%Z -> (15*(12*Z.of_nat (upperP k)+16+4*contact k)<=352*4^Z.of_nat (upperP k))%Z ->
 gapF (fun U=>edgeB k (lin3e786_switch.secondOut k (S (rootDate k)) U)) k.
Proof.
 intros K M X0 X3 W. destruct (lin3xv7_slot.slot_edge k (PeanoNat.Nat.lt_le_incl _ _ K) M X0 X3 W) as (m & G & Sl & G3 & Gb). unfold gapF. cbv zeta. set (P:=upperP k) in *. pose proof (lin3xe3_root.big_up k (PeanoNat.Nat.lt_le_incl _ _ K)) as Big. fold P in Big.
 intros U y s Y Lim H. set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold limit in Lim;lia)) as S0.
 assert (Mono:(lin3e93_sweep.p4 P<=lin3e93_sweep.p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;lia). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 unfold lin3f27_link.frontAt in H. cbn [lin3f27_link.fK lin3f27_link.fH] in H.
 pose proof (lin3f23_read.lift_any 19 (lin3e93_sweep.p4 P) Q lin3e93_sweep.KE 0 y 3 s ltac:(unfold lin3f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
 destruct (lin3e714_step.bank_marker (19+1) (lin3e93_sweep.p4 Q) lin3e93_sweep.KE 0 y 3 s G ltac:(clear;lia) ltac:(clear - Mono P Q S0;lia) ltac:(clear - Mono P Q X1;lia) ltac:(unfold Q,Pnx in Y;(clear - Big P Y;lia)) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];(clear - Gb P Q S0;lia)) ltac:(clear - Gb P Q;lia)) as (a & E & V).
 change (lin3e105_skel.rN G) with (lin3e105_skel.rN G) in G3. rewrite G3 in V.
 do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 0 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split.
 - unfold lin3f27_link.frontAt. exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) V).
 - unfold edgeB. rewrite Sl. reflexivity.
Qed.
End lin3ya4_occ0.

Module lin3ya4_rt1.
(* A root of the child as one argument.
   RootAny : date, marker, body and exit front, with lin3ya4_rear0.RootSweep, lin3ya6_parts.RootLawB, and a reading for any rear. *)
(* A root over any bottom: date u = C or C+1, row two's marker of date C, body B, exit front f; swept, with a law for any rear and a reading for any rear; at date C+1 the reading has one layer more *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation limit := lin3e714_train.limit.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt
 lin3e671_law.rootDate.
Definition readU (B:list run->list run) (f:lin3f27_link.front) k lo hi : Prop := let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> lin3f27_link.frontAt 19 P lin3f27_link.FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3f27_link.frontAt 21 (Pnx P) f y' e' /\ y+lo<=y'<=y+hi /\ den (B U) 0inf=obj (den U 0inf).
Definition RootAny n0 u B f lo : Prop := let k:=level (S n0) in let C:=rootDate k in
 ((u=C /\ lo=0) \/ (u=S C /\ lo=upperP k+3)) /\ lin3ya4_rear0.RootSweep k u (mk2 C) /\
 lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG u (mk2 C) B f) /\ readU B f k lo (4*upperP k+13).
Definition overTail k u (B:list run->list run) (F:list run->list run) (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop :=
 fun U => TD (lin3ya4_rear0.rearOf k u (mk2 (rootDate k)) (B (F U))).
End lin3ya4_rt1.

Module lin3ya4_miss2.
(* The missing root (AP < contact < toll) at either head digit, C of either parity.
   readX x mg k B f gr : the register (digit x, StepX x) in front of the root's rear B leaves it with front f and size + gr. x = 1 is the line's reading,
   x = 0 the child's; lin3ya4_fl2 proves the readings. growT, growV : the growth of the readings; even_nums : the numbers of an even root date. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound
 lin3e671_law lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured
 lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee LpN lin3h15_e504_hist.due lin3xt2_walk.leanRearG lin3e716_rear.fall upperP.
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation slots := lin3e720_land.slots.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation margin := lin3e714_reserve.margin.
Local Notation StepX := lin3xu3_core.StepX.
Local Notation frontX := lin3xu3_core.frontX.
Definition digit (f:lin3f27_link.front) x := match f with lin3f27_link.F1 => 1-x | _ => x end.
Definition readX x mg k (B:list run->list run) (f:lin3f27_link.front) gr : Prop := let P:=upperP k in
 forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> frontX x mg P y s ->
 exists o l e,StepX x s o l e /\ margin (mg+1) (p4 (Pnx P)) (lin3f27_link.fK f) (digit f x) (y+gr) 3 e /\ forall X,den (B X) 0inf=o (den X 0inf).
Section Kinds.
Variables (x k:nat).
Local Notation P := (upperP k).
Hypothesis X01 : x<=1.
Hypothesis K : 6<=k.
(* two trains in a row, with the fee of an odd root *)
Definition growT := if rootDate k mod 4=?1 then 2*P+7 else 4*P+10+x.
(* ---- an even date ---- *)
Local Transparent lin3e716_rear.fall.
Lemma even_nums : rootDate k mod 2=0 -> lin3ya4_miss0.missing k -> let y:=contact k in let J:=lin3e716_rear.fall (low k) y in
 976<=P /\ (3*tollL P-3*y<=8*4^Z.of_nat P+100*Z.of_nat P)%Z /\ 1<=J<P /\ (0<=lin3e108_end.UKg J-(lin3e108_end.UKg P-y))%Z /\ (4^Z.of_nat P<=KR P)%Z /\ (799*4^Z.of_nat P<=100*y)%Z.
Proof.
 intros Ev Pr y J. pose proof (root_date k K) as F. pose proof (lin3xe3_root.big_up k K) as Big. split;[exact Big|].
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as A1. pose proof (lin3e38_sz.AP_R _ Rg) as A2.
 pose proof (lin3e38_sz.n_A _ Rg) as N1. unfold lin3ya4_miss0.missing in Pr. fold y in Pr. destruct (lin3exi_bottom.size_facts P Big) as (w & W1 & _ & W2 & _). rewrite lin3e93_sweep.p4_eq in W1.
Local Transparent tollL.
split;[unfold tollL in *;lia|].
Local Opaque tollL.
destruct (lin3xt2_root.even_half _ Ev) as (E1 & _).
 pose proof (lin3x05_one.root_large k K) as L12. pose proof (lin3e669_origin.bottom_age k _ K F) as Age.
 assert (Res:(y mod lin3e9_inv.mZ (dh (low k))=dc (low k))%Z).
 { unfold y,lin3x05_guard.contact. rewrite E1. pose proof (Nat.Div0.mul_div_le (rootDate k) 2) as HD. rewrite lin3e669_origin.bottom_price by lia.
   exact (proj2 (lin3e504_class.marker_class k (S (rootDate k)) (rootDate k/2) ltac:(lia) ltac:(lia)) ltac:(lia)). }
 destruct (proj2 (lin3e695_drop.aligned_drop (low k) y (lin3e695_base.root_lined k K) Res Pr)) as (B1 & B2 & _).
 split;[exact B1|]. split;[exact B2|]. lia.
Qed.
Local Opaque lin3e716_rear.fall.
Definition growV := match snd (slots k (rootDate k)) with None => P+5 | Some _ => 3*P+8+x end.
End Kinds.
End lin3ya4_miss2.

Module lin3ya4_fl2.
(* The readings of the missing root (AP < contact < toll) at either head digit, with any floor f (lin3xx3_fit.floorOK).
   strip_one, strip_three : the ladder past AP at an odd date; tape_two : two trains; read_fall, read_lean : the fall and the lean rear at an odd date;
   even_any : an even date. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound
 lin3e671_law lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured
 lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Notation contact := lin3x05_guard.contact.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee LpN lin3h15_e504_hist.due lin3xt2_walk.leanRearG lin3e716_rear.fall upperP.
Local Notation low k := (lin3e257_measured.lowD k 3).
(* the rear of an even date as gaps, for all values at once, so that no number is unfolded *)
Local Notation slots := lin3e720_land.slots.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation rN := lin3e105_skel.rN.
Local Notation fitF := lin3xx3_fit.fitF.
Local Notation readX := lin3ya4_miss2.readX.
Local Notation digit := lin3ya4_miss2.digit.
Local Notation growT := lin3ya4_miss2.growT.
Local Notation growV := lin3ya4_miss2.growV.
Local Notation endRes := lin3exi_bottom.endRes.
Local Transparent lin3xt2_walk.leanRearG lin3e766_lean.slotChild.
Lemma rear_gaps P x G K a b R : trailRuns [lin3e525_tick.sixGap P] (lin3xt2_walk.leanRearG P x G K a b R)
 =trailRuns (lin3e525_tick.sixGap P::lin3xt2_read.tailGs P K x) (runsA K (Some (Z.to_N (Z.of_N G-4*(tollL P-x)-12))) (runsA P a (runsB P b R))).
Proof. reflexivity. Qed.
Local Opaque lin3xt2_walk.leanRearG.
Section Kinds.
Variables (x k f:nat) (mg:Z).
Local Notation P := (upperP k).
Hypothesis X01 : x<=1.
Hypothesis K : 6<=k.
Hypothesis Fo : lin3xx3_fit.floorOK P f.
Hypothesis R0 : rOK mg.
Hypothesis R1 : rOK (mg+1).
Theorem strip_one i : rootDate k mod 4=1 -> k+5+S i<P -> S i+f<=P -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) -> readX x mg k (lin3xv9_high.highB k i) F1 (2*P+6+x).
Proof.
 intros M J J2 Ps On y s Y Lim Fr. pose proof (lin3xv9_high.odd_one _ M) as Odd.
 destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _).
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 3).
 { pose proof (lin3xx3_high.high_facts k f i K Odd J J2 Fo Ps On) as Fa. destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & N & Q & _ & _ & _ & Cb & C4 & _). subst q.
   exact (lin3xv7_num.rung_rest P (S i) n T g 3 ltac:(clear - J K;lia) ltac:(clear - J K;lia) N ltac:(clear;lia) Fu (proj1 Cb) (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4)). }
 destruct (lin3xx3_high.high_read x mg k f i g 3 y s X01 K Odd J J2 Fo Ps On Rm R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - replace (y+(2*P+6+x)) with (y+2*P+6+x) by lia. exact Mg.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem strip_three i : rootDate k mod 4=3 -> k+5+S i<P -> S i+f<=P -> lin3xu2_root.pastSlot k -> onStrip P (S i) (contact k) -> readX x mg k (lin3xv9_high.highB k i) FV (4*P+13).
Proof.
 intros M J J2 Ps On y s Y Lim Fr. pose proof (lin3xv9_high.odd_three _ M) as Odd.
 pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) K Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 pose proof (lin3xx3_high.high_facts k f i K Odd J J2 Fo Ps On) as Fa.
 destruct (lin3xv7_num.lowered_band P (S i) (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 assert (Rm:let '(_,(q,n,T,_)):=cascadeH P i (contact k) in lin3xv7_num.roomAt P (2*P+2-S i) (lin3xv7_num.restRung g q n T) 1).
 { destruct (cascadeH P i (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & Nn & Qe & _ & _ & _ & Cb & _ & Sk & St). subst q.
   refine (lin3xv7_num.rung_rest P (S i) n T g 1 ltac:(clear - L;lia) ltac:(clear - J K;lia) ltac:(exact Nn) ltac:(clear;lia) _ (proj1 Cb) _);[exact Fu|]. exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;(clear - Bg LoY NA Y3;lia)) LoY (lin3xv9_three.rung_low P i _ ltac:(clear - J K;lia) X3 On) Sk St). }
 destruct (lin3xx3_high.high_read x mg k f i g 1 y s X01 K Odd J J2 Fo Ps On Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3xu3_core.lone_word (mg+1) P (1-x) (y+2*P+6+x) e1 gf ltac:(clear;lia) ltac:(unfold lin3f10_guard.rOK in R1;(clear - R1;lia)) L M4 Ch ltac:(unfold Pnx in Y;(clear - L Y;lia)) ltac:(clear - L Lim X01;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - cbn [digit lin3f27_link.fK]. replace (1-(1-x)) with x in End by (clear - X01;lia). replace (y+(4*P+13)) with (y+2*P+6+x+(1-x)+(2*P+3)+3) by lia. exact End.
 - intro X. unfold lin3xv9_high.highB. cbv zeta. rewrite S3. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
Theorem tape_two J n g0 gs r0 : rootDate k mod 2=1 -> Forall (fitF P f) (g0::gs) -> (forall b,endRes b (g0::gs)=2) -> 1<=J<=2*P -> f+1<=n<=P -> length (g0::gs)+J+n=2*P+2 ->
 fitF P f r0 /\ rN r0=2 -> readX x mg k (fun X=>let '(_,_,a,b):=slots k (rootDate k) in trailRuns (g0::gs) (runsA J (Some r0) (runsA n a (runsB P b X)))) (lin3xv9_fall.exitF k) (growT x k).
Proof.
 intros Odd Fit Last Kb Nb Sum (Rf & Rr) y s Y Lim Fr. pose proof (root_date k K) as Dt. pose proof (lin3x05_one.root_large k K) as L12.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & Ch & M4 & _). pose proof (proj1 Rg) as Big. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in Bg.
 pose proof (lin3xx3_fit.floor_le P f Fo) as Hf. rewrite (lin3xv7_root.p4_scale P) in Hf.
 unfold lin3xv9_fall.exitF,lin3ya4_miss2.growT. destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M];rewrite M;cbn [Nat.eqb].
 - destruct (lin3xu3_back.root_fee k K Odd M) as (g & S1 & ((Fl & Fu) & Fr3)). rewrite S1.
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;split;[(clear - Bg Fl Fr3 Hf;nia)|exact Fu]).
   destruct (lin3xz3_train.two_trains x P f X01 Fo J n g0 gs r0 g mg y s Fit Last Kb Nb Sum Rf Rr Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
   exists o,l,e. split;[exact Run|]. split;[rewrite Fr3 in Mg;replace (y+(2*P+7)) with (y+2*P+7) by lia;exact Mg|]. intro X. exact (D _).
 - destruct (lin3i24_root.third_facts k (rootDate k) K Dt L12 M) as (L & Pr). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
   match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end. rewrite S3.
   destruct Pr as (((Ya & Yb) & Yr) & Pb & _ & Rb).
   assert (N0:(0<=p4 (Pnx P))%Z) by exact (lin3f27_link.p4_nonneg _).
   assert (Fe:fitF P f g) by (unfold lin3xx3_fit.fitF;rewrite (lin3xv7_root.p4_scale P) in Ya;(clear - Bg Hf Ya Yb g;lia)).
   destruct (lin3xz3_train.two_trains x P f X01 Fo J n g0 gs r0 g mg y s Fit Last Kb Nb Sum Rf Rr Fe R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
   change (rN g) with (lin3e105_skel.rN g) in Mg. rewrite Yr in Mg.
   pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+2*P+7)) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word x P X01 ltac:(lia) gf (mg+1) (y+2*P+7) e Ch Pb Rb R1 ltac:(lia) WE Mg) as (o2 & l2 & fe & S2 & M2 & D2).
   do 2 eexists. exists fe. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ Run S2)|]. split.
   + replace (y+(4*P+10+x)) with (y+2*P+7+(2*P+3+x)) by lia. exact M2.
   + intro X. rewrite D,D2. reflexivity.
Qed.
Theorem read_fall : rootDate k mod 2=1 -> k+5+(P-f)<P -> lin3xx3_fall.fallAt k f -> readX x mg k (lin3xx3_fall.fallB k f) (lin3xv9_fall.exitF k) (growT x k).
Proof.
 intros Odd J Fa y s Y Lim Fr. pose proof (lin3xx3_fall.fall_numbers k f Fo K Odd J Fa) as Nm. destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & _). pose proof (proj1 Rg) as Big. pose proof (Nat.div_mod_eq P 4) as D4.
 pose proof Fo as (F512 & F128 & Fh & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). pose proof (Nat.div_mod_eq P 2) as D2. pose proof (Nat.mod_upper_bound P 2 ltac:(lia)) as B2.
 destruct (lin3xv9_fall.root_slot k K Odd) as (g & b & Sg). cbv zeta in Nm.
 destruct (cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Nm as (Len & N & Q & All & Rb & Rm & _).
 assert (Pn:(p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)))%Z) by apply lin3xu3_num.pnx_big.
 pose proof (scale_pos P) as X1. assert (Sq:(scale P<=scale P*scale P /\ scale P*scale P<=(scale P*scale P)*(scale P*scale P))%Z) by (split;(clear - Big D4 F2 J M4 Rm X1;nia)).
 pose proof (lin3xu9_mark.scale_mono f P ltac:(lia)) as Hf. pose proof (scale_pos f) as H1.
 assert (Hs:p4 f=scale f) by apply lin3xv7_root.p4_scale.
 assert (Ld:Forall (fitF P f) (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))).
 { unfold dropped. apply Forall_app. split.
   - rewrite Forall_map. cbn [app]. constructor.
     + unfold lin3xx3_fit.fitF,sixLabel. pose proof (lin3e17_law.LpN_Z P) as LP. fold (scale (S P)) in LP. rewrite scaleS in LP. clear - Big D2 D4 F2 Fh H1 Hf Hs LP M4 Pn Q Sq X1;lia.
     + eapply Forall_impl;[|exact All]. intros m Hm. cbv beta in Hm. unfold lin3xx3_fit.fitF. lia.
   - constructor;[|constructor]. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3xx3_read.six_fit P f q Fo ltac:(clear - Big F2 N Q;lia) ltac:(clear - Big F2 N Q;lia)). }
 assert (Le:forall b0,endRes b0 (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=2).
 { intro b0. unfold dropped. rewrite lin3exi_bottom.endRes_snoc. replace (Z.to_N (Z.of_nat (6*lin3k_phi.Lp q+2)-2)) with (lin3e525_tick.sixGap q) by (rewrite <-lin3xe3_bottom.six_as;lia). exact (lin3e111_int.six_res q). }
 assert (Ln:length (dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2)))=P-f+2) by (unfold dropped;rewrite length_app,length_map,length_app;cbn [length] in *;lia).
 set (ds:=dropped ((sixLabel P::ws)++[v]) (Z.of_nat (6*lin3k_phi.Lp q+2))) in *. destruct ds as [|g0 gs] eqn:Ed;[cbn [length] in Ln;lia|].
 set (r0:=Z.to_N (-T-8*Z.of_N (LpN q)-6)).
 assert (Rf:fitF P f r0).
 { unfold lin3xx3_fit.fitF,r0. rewrite Hs,Pn. clear - Rb Sq H1 X1. lia. }
 assert (Rz:(0<= -T-8*Z.of_N (LpN q)-6)%Z) by (clear - Rb H1;lia).
 destruct (tape_two q n g0 gs r0 Odd Ld Le ltac:(clear - Big F128 N Q;lia) ltac:(clear - N;lia) ltac:(clear - Big F2 Ln Q;lia) (conj Rf (lin3xv9_fall.mod4_two _ Rz Rm)) y s Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold lin3xx3_fall.fallB. cbv zeta. rewrite Sg. unfold leanBack. rewrite Ec. fold ds. rewrite Ed. reflexivity.
Qed.
Theorem read_lean : rootDate k mod 2=1 -> lin3xx3_fall.leanAt k f -> readX x mg k (lin3xv9_fall.leanB k) (lin3xv9_fall.exitF k) (growT x k).
Proof.
 intros Odd La y s Y Lim Fr. destruct (lin3xx3_fall.lean_nums k f K Odd La) as (_ & Cap & Kb & Dk). set (j:=lin3e716_rear.fall (low k) (contact k)) in *.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (proj1 Rg) as Big. destruct La as (Lo & Hi).
 destruct (lin3xx3_fall.lead_fit P f j (contact k) Fo Rg Lo Hi Kb Dk) as (Fit & Ln & Le). pose proof (lin3xx3_fall.lead_rest P f j (contact k) Fo Rg Lo Hi Kb Dk) as Rs.
 assert (E:lin3exi_bottom.leadU P j (contact k)=lin3e525_tick.sixGap P::lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-contact k)+14))) by reflexivity.
 rewrite E in Fit,Ln,Le. set (gs:=lin3e108_l1.leanGs j (P-j-1) (Z.to_N (3*(tollL P-contact k)+14))) in *. set (r0:=Z.to_N (Z.of_N (lin3e525_tick.sixGap P)-4*(tollL P-contact k)-12)) in *.
 assert (Hh:f+1<=P<=P) by (destruct Fo as (F512 & F128 & Fh & _);pose proof (Nat.div_mod_eq P 2);clear - F512 Fh H;lia).
 assert (Sum:length (lin3e525_tick.sixGap P::gs)+j+P=2*P+2) by (rewrite Ln;clear - Kb;lia).
 assert (Kc:1<=j<=2*P) by (clear - Kb;lia).
 destruct (tape_two j P (lin3e525_tick.sixGap P) gs r0 Odd Fit Le Kc Hh Sum Rs y s Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X). unfold lin3xv9_fall.leanB. cbv zeta. fold j. destruct (slots k (rootDate k)) as [[[m G] a] b].
 rewrite (lin3exi_bottom.rear_shape P j (contact k) a b X),E. reflexivity.
Qed.
(* ---- an even date ---- *)
Theorem even_any : rootDate k mod 2=0 -> lin3ya4_miss0.missing k -> (contact k+8*Z.of_N (LpN f)<=tollL P)%Z -> readX x mg k (lin3xt2_even.leanB k) (lin3xt2_even.evenFront k) (growV x k).
Proof.
 intros Ev Ms Hi y s Y Lim Fr. destruct (lin3ya4_miss2.even_nums x k X01 K Ev Ms) as (Big & N2 & Kb & Dk & Kr & N8). set (j:=lin3e716_rear.fall (low k) (contact k)) in *.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_sz.RegSz P) in Rg.
 destruct (lin3xt2_even.slot_even k K Ev) as (m & G & b & Es & G1 & G2 & Wd).
 destruct (lin3exi_bottom.size_facts P Big) as (w & EW & Ew & Wp & T1 & T2 & _).
 pose proof Fo as (F512 & F128 & Fh & _). assert (F2:2*f<=P) by (pose proof (Nat.div_mod_eq P 2);lia). assert (Hl:(p4 f<=w)%Z) by (rewrite Ew;apply lin3x11_debris.p4_mono;lia).
 assert (Pu:(p4 P<=p4 (Pnx P))%Z) by (apply lin3x11_debris.p4_mono;unfold Pnx;lia).
 assert (Lead:Forall (fitF P f) (lin3exi_bottom.leadU P j (contact k)) /\ length (lin3exi_bottom.leadU P j (contact k))=P-j+2 /\ (forall b,endRes b (lin3exi_bottom.leadU P j (contact k))=2)).
 { destruct (Z_le_gt_dec (100*contact k) (1066*4^Z.of_nat P)) as [H|H].
   - destruct (lin3xt2_read.tail_ok P j (contact k) Big N2 H Kb Dk) as (Fl & Ll & Lr).
     change (lin3exi_bottom.leadU P j (contact k)) with (lin3e525_tick.sixGap P::lin3xt2_read.tailGs P j (contact k)). split;[|split].
     + constructor;[exact (lin3xx3_read.six_fit P f P Fo ltac:(lia) (le_n _))|]. eapply Forall_impl;[|exact Fl]. intros h Hh. cbv beta in Hh. unfold lin3xx3_fit.fitF. lia.
     + cbn [length]. rewrite Ll. lia.
     + intro b0. cbn [lin3exi_bottom.endRes]. apply Lr.
   - refine (lin3xx3_fall.lead_fit P f j (contact k) Fo Rg _ Hi Kb Dk). change (scale P) with (4^Z.of_nat P)%Z. pose proof (lin3e38_sz.A_big _ Rg). lia. }
 destruct Lead as (Fit & Ln & Le).
 set (r0:=Z.to_N (Z.of_N G-4*(tollL P-contact k)-12)).
 assert (Rs:fitF P f r0 /\ rN r0=rN G).
 { rewrite <-(lin3e93_sweep.p4_eq P) in N2,Kr,N8. unfold lin3ya4_miss0.missing in Ms. assert (Q0:(w<=Z.of_N G-4*(tollL P-contact k)-12)%Z) by lia.
   split;[unfold lin3xx3_fit.fitF,r0;lia|]. unfold r0,lin3e105_skel.rN. apply Nat2Z.inj. rewrite !N_nat_Z,!N2Z.inj_mod,Z2N.id by lia. change (Z.of_N 4) with 4%Z.
   replace (Z.of_N G-4*(tollL P-contact k)-12)%Z with (Z.of_N G+(-(tollL P-contact k)-3)*4)%Z by ring. apply Z_mod_plus_full. }
 destruct Rs as (Rf & Rr).
 assert (E:lin3exi_bottom.leadU P j (contact k)=lin3e525_tick.sixGap P::lin3xt2_read.tailGs P j (contact k)) by reflexivity.
 rewrite E in Fit,Ln,Le.
 destruct (lin3xz3_train.first_train x P f X01 Fo j _ _ r0 mg y s Fit Le ltac:(clear - Big EW G1 Kb Kr N2 N8 T1 Wp j;lia) ltac:(rewrite Ln;(clear - Big EW G1 Kb Kr Ln N2 N8 T1 Wp j;lia)) Rf R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 rewrite Ln,Rr in Mg. replace (y+(P-j+2+j+3)) with (y+(P+5)) in Mg by lia.
 unfold lin3xt2_even.evenFront,lin3ya4_miss2.growV,lin3xt2_even.leanB. cbv zeta. fold j. rewrite Es. cbn [snd].
 destruct b as [sv|];cbn [lin3xt2_read.wordOK] in Wd.
 - destruct Wd as (Rg1 & Pb & Ch & Rb). rewrite Rg1 in Mg. pose proof (lin3f27_link.limit_mono P (2*P+1) ltac:(lia)) as L2.
   assert (WE:lin3e723_train.wideEnough P (y+(P+5))) by (unfold lin3e723_train.wideEnough;lia).
   destruct (lin3ya4_miss1.older_word x P X01 ltac:(clear - F512;lia) sv (mg+1) (y+(P+5)) e Ch Pb Rb R1 ltac:(clear - Big EW G1 Kb Kr N2 N8 T1 Wp Y j;lia) WE Mg) as (o2 & l2 & fe & S2 & M2 & D2).
   do 2 eexists. exists fe. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ Run S2)|]. split;[replace (y+(3*P+8+x)) with (y+(P+5)+(2*P+3+x)) by lia;exact M2|].
   intro X. rewrite <-D2,<-(D _),rear_gaps. reflexivity.
 - rewrite Wd in Mg. exists o,l,e. split;[exact Run|]. split;[exact Mg|]. intro X. rewrite <-(D X),rear_gaps. reflexivity.
Qed.
End Kinds.
End lin3ya4_fl2.

Module lin3ya4_occ1.
(* The occupied root above 352/15 X read at either digit (lin3ya4_miss2.readX).
   rung_three : C = 3 mod 4, any rung j with charge(lowered) <= 26.66 X: exit FV, growth 4P+13. rung_one : C = 1 mod 4, any rung: exit F1, growth 2P+6+x.
   cell_room, cell_take : C = 3 mod 4, rung 0 in the collision cell: the rest holds the word with room (room7), or a rung of the KE ladder takes it
   (rung_takes): exit FV. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e525_tick
 lin3e573_order lin3e659_bound lin3e671_law lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e668_law lin3e259_index
 lin3e257_measured lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed lin3ya4_miss2.
Local Notation contact := lin3x05_guard.contact.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation casB := lin3xv7_root.casB.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut LpN
 lin3h15_e504_hist.due upperP lin3xw8b_num.thinF.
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
 destruct (lin3xu3_back.root_fee k (PeanoNat.Nat.lt_le_incl _ _ K) Odd M) as (g & S1 & ((Fl & Fu) & Fr3)).
 destruct (lin3xv7_root.root_nums k (PeanoNat.Nat.lt_le_incl _ _ K) Odd) as (Rg & Ch & M4 & _).
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 3).
 { pose proof (lin3xv7_root.rung_facts k j (PeanoNat.Nat.lt_le_incl _ _ K) Odd J J2 Cap On) as Fa. destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & Cb & C4 & _).
   exact (lin3xu3_num.rest_ok P g _ Rg Ch M4 Fl Fu Fr3 Cb C4). }
 destruct (lin3xv7_root.rung_read x mg k j g 3 y s X01 (PeanoNat.Nat.lt_le_incl _ _ K) Odd J J2 Cap On ltac:(lia) Fu Rm R0 R1 Y Lim Fr) as (o & l & e & Run & Mg & D).
 exists o,l,e. split;[exact Run|]. split.
 - replace (y+(2*P+6+x)) with (y+2*P+6+x) by lia. exact Mg.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S1. exact (D _).
Qed.
Theorem rung_three j : rootDate k mod 4=3 -> k+5+j<P -> j<=P/2 -> onStrip P j (contact k) -> (150*lin3e772_index.chargeAt P (lowered P j (contact k))<=3999*scale P)%Z ->
 readX x mg k (casB k j) FV (4*P+13).
Proof.
 intros M J J2 On W y s Y Lim Fr. pose proof (odd3 _ M) as Odd.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as Dt. pose proof (lin3x05_one.root_large k (PeanoNat.Nat.lt_le_incl _ _ K)) as L12.
 destruct (lin3xv7_root.root_nums k (PeanoNat.Nat.lt_le_incl _ _ K) Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(clear - K;lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K) Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K) Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 pose proof (lin3xv7_root.rung_facts k j (PeanoNat.Nat.lt_le_incl _ _ K) Odd J J2 Cap On) as Fa.
 destruct (lin3xv7_num.lowered_band P j (contact k) ltac:(lia) X3 On) as (Y3 & LoY & _).
 assert (Rm:let '(_,(_,n,T,_)):=cascade P j (contact k) in lin3xv7_num.roomAt P (2*P+2) (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { destruct (cascade P j (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & _ & _ & _ & _ & _ & _ & Sk & St).
   exact (lin3xv7_three.three_room P _ _ _ n T RA Ch M4 Yb Zb Y3 ltac:(unfold lin3e772_index.chargeAt in LoY;pose proof (lin3e38_sz.n_A P Rg) as NA;change (4^Z.of_nat P)%Z with (scale P) in NA;pose proof (lin3e38_sz.A_big P Rg) as Bg;change (4^Z.of_nat P)%Z with (scale P) in Bg;lia) LoY W Sk St). }
 destruct (lin3xv7_root.rung_read x mg k j g 1 y s X01 (PeanoNat.Nat.lt_le_incl _ _ K) Odd J J2 Cap On ltac:(lia) Fu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;(clear - L;lia))) as Lm.
 destruct (lin3xu3_core.lone_word (mg+1) P (1-x) (y+2*P+6+x) e1 gf ltac:(clear;lia) ltac:(unfold lin3f10_guard.rOK in R1;(clear - R1;lia)) L M4 Ch ltac:(unfold Pnx in Y;(clear - L Y;lia)) ltac:(clear - L Lim X01;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - cbn [digit lin3f27_link.fK]. replace (1-(1-x)) with x in End by lia. replace (y+(4*P+13)) with (y+2*P+6+x+(1-x)+(2*P+3)+3) by (clear - X01;lia). exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
(* the collision cell, rung 0: the rest holds the word with room *)
Theorem cell_room : rootDate k mod 4=3 -> k+5<P -> onStrip P 0 (contact k) -> lin3xw8b_num.room7 P (lin3xw8_root.restAt k) 1 -> readX x mg k (casB k 0) FV (4*P+13).
Proof.
 intros M J On Hr y s Y Lim Fr. pose proof (odd3 _ M) as Odd.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as Dt. pose proof (lin3x05_one.root_large k (PeanoNat.Nat.lt_le_incl _ _ K)) as L12.
 destruct (lin3xv7_root.root_nums k (PeanoNat.Nat.lt_le_incl _ _ K) Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K) Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K) Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 pose proof (lin3xv7_root.rung_facts k 0 (PeanoNat.Nat.lt_le_incl _ _ K) Odd ltac:(clear - J;lia) ltac:(clear;lia) Cap On) as Fa.
 assert (Rm:let '(_,(_,n,T,_)):=cascade P 0 (contact k) in 0=0 /\ lin3xw8b_num.room7 P (lin3xv7_num.restRung g (P+(P-n)) n T) 1).
 { unfold lin3xw8_root.restAt in Hr. cbv zeta in Hr. rewrite S3 in Hr. destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]]. destruct Fa as (_ & _ & Q & _).
   unfold lin3xv7_num.restRung. replace (P+(P-n)) with q by lia. exact (conj eq_refl Hr). }
 destruct (lin3xw8b_root.rung_read7 x mg k 0 g 1 y s X01 (PeanoNat.Nat.lt_le_incl _ _ K) Odd ltac:(clear - J;lia) ltac:(clear;lia) Cap On ltac:(clear;lia) Fu Rm R0 R1 Y Lim Fr) as (o1 & l1 & e1 & S1 & M1 & D1).
 pose proof (lin3f27_link.limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as Lm.
 destruct (lin3xu3_core.lone_word (mg+1) P (1-x) (y+2*P+6+x) e1 gf ltac:(clear;lia) ltac:(unfold lin3f10_guard.rOK in R1;(clear - R1;lia)) L M4 Ch ltac:(unfold Pnx in Y;(clear - L Y;lia)) ltac:(clear - L Lim X01;lia) Pb Rb M1) as (e & It & End).
 do 2 eexists. exists e. split;[exact (lin3xu3_core.StepX_trans _ _ _ _ _ _ _ _ S1 (lin3xu3_core.itemX x _ _ _ It))|]. split.
 - cbn [digit lin3f27_link.fK]. replace (1-(1-x)) with x in End by lia. replace (y+(4*P+13)) with (y+2*P+6+x+(1-x)+(2*P+3)+3) by (clear - X01;lia). exact End.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. rewrite D1,lin3f23_bottom.frozen_rear. reflexivity.
Qed.
(* a rung of the KE ladder takes the rest *)
Theorem cell_take : rootDate k mod 4=3 -> k+5<P -> onStrip P 0 (contact k) -> lin3xw8b_num.rung_takes P (lin3xw8_root.restAt k) -> readX x mg k (casB k 0) FV (4*P+13).
Proof.
 intros M J On (w & Wh & CB & Eb) y s Y Lim Fr. pose proof (odd3 _ M) as Odd. rewrite <-(N2Z.inj_mul 6) in Wh.
 pose proof (root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as Dt. pose proof (lin3x05_one.root_large k (PeanoNat.Nat.lt_le_incl _ _ K)) as L12.
 destruct (lin3xv7_root.root_nums k (PeanoNat.Nat.lt_le_incl _ _ K) Odd) as (Rg & Ch & M4 & X3 & X0).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as RA. change (lin3e38_lvl.PL k 1) with P in RA.
 destruct (lin3e722_price.three_prices k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K) Dt L12 M) as (_ & Yb & Zb). pose proof (lin3i24_root.third_slots k (rootDate k) ltac:(lia) L12 M) as S3. cbv zeta in S3.
 destruct (lin3i24_root.third_facts k (rootDate k) (PeanoNat.Nat.lt_le_incl _ _ K) Dt L12 M) as (L & _ & Pb & _ & Rb). set (u:=S (lin3e668_law.finalCall (rootDate k))) in *.
 match type of S3 with _=(_,_,Some ?a,Some ?b) => set (g:=a) in *;set (gf:=b) in * end.
 assert (Fu:(Z.of_N g<=64*p4 (Pnx P))%Z).
 { pose proof (lin3e722_place.good_fee P _ _ RA M4 Yb Zb) as (Fu & _). change (Z.to_N _) with g in Fu. pose proof (lin3f27_link.p4_nonneg (Pnx P)). lia. }
 pose proof (lin3xv7_root.rung_facts k 0 (PeanoNat.Nat.lt_le_incl _ _ K) Odd ltac:(lia) ltac:(lia) Cap On) as Fa.
 unfold lin3xw8_root.restAt in CB,Eb. cbv zeta in CB,Eb. rewrite S3 in CB,Eb.
 destruct (cascade P 0 (contact k)) as [ws [[[q n] T] v]] eqn:Ec. destruct Fa as (Len & N & Q & All & Tk & T0 & _).
 destruct ws as [|w0 ws];[|discriminate Len]. cbn [List.app List.map] in All. inversion_clear All as [|? ? Hm _].
 set (g1:=Z.to_N (Z.of_N g-4-shortCost q n T)) in *.
 destruct (lin3xw8b_read.read_coll7 x mg P (Z.to_N (v-2)) (Z.to_N (shortToken q n T-2)) g1 gf w y s X01 ltac:(pose proof (proj1 Rg);lia) M4 Ch
   R0 R1 Hm Tk T0 Wh CB Eb Pb Rb Y Lim Fr) as (o & l & e & S1 & Me & D).
 exists o,l,e. split;[exact S1|]. split.
 - cbn [digit lin3f27_link.fK]. replace (y+(4*P+13)) with (y+4*P+13) by lia. exact Me.
 - intro X. unfold lin3xv7_root.casB. cbv zeta. rewrite S3. unfold cascadeBack. rewrite Ec. unfold dropped,shortTape. cbn [List.app List.map].
   replace (q+n+3) with (2*P+3) by (clear - L N Q;lia). exact (D X).
Qed.
End Kinds.
End lin3ya4_occ1.

Module lin3ya4_low0.
(* A size fact for the occupied root at C = 1 mod 4 with contact <= 6 X, read by the child: the middle fee fits its window. *)
Import lin3e38_sz lin3e669_origin lin3e259_index lin3e716_fields lin3e39_sz lin3e722_cap lin3e723_word lin3e723_intro lin3e42_fast lin3b2_rle
 lin3e671_law lin3e223_place lin3f10_guard lin3e714_reserve lin3e707_cost lin3e714_train lin3e38_lvl lin3e93_sweep lin3e20_zone lin3e786_switch
 lin3f40_pay lin3f27_link lin3e131_tgw lin3e735_fee lin3x05_word.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom lin3e716_iter.rearAfter p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Lemma square6 P x : RegA P -> lin3xv5_poly.widePriceV P x -> (p4 (2*P+1)<=Z.of_N (middleFee P x)<=64*p4 (2*P+4))%Z.
Proof.
 intros R [B [H _]]. pose proof (lin3e722_cap.og_full P R) as O. pose proof (lin3e38_sz.A_big P (proj1 R)) as L.
 unfold middleFee. rewrite !p4_eq.
 replace (Z.of_nat (2*P+1)) with (Z.of_nat P+Z.of_nat P+1)%Z by lia. replace (Z.of_nat (2*P+4)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
 rewrite !Z.pow_add_r by lia. change (4^1)%Z with 4%Z. change (4^4)%Z with 256%Z.
 set (A:=(4^Z.of_nat P)%Z) in *.
 assert (E:(0<=A*x /\ A*x<=6*(A*A))%Z) by nia. assert (E2:(1000000*A<=A*A)%Z) by nia.
 rewrite Z2N.id by lia. split;lia.
Qed.
Local Close Scope Z_scope.
Local Open Scope nat_scope.
End lin3ya4_low0.

Module lin3ya4_rt0.
(* The child's reading of the merge root (C = 1 mod 4, contact <= 6 X) over any bottom U (occ_bottomU). *)
Import lin3e38_sz lin3e669_origin lin3e259_index lin3e716_fields lin3e39_sz lin3e722_cap lin3e723_word lin3e723_intro lin3e42_fast lin3b2_rle
 lin3e671_law lin3e223_place lin3f10_guard lin3e714_reserve lin3e707_cost lin3e714_train lin3e38_lvl lin3e93_sweep lin3e20_zone lin3e786_switch
 lin3f40_pay lin3f27_link lin3e131_tgw lin3e735_fee lin3x05_word.
Local Opaque lin3e27_geo.lam2 lin3e554_source.initialUpper lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured
 lin3e712_rest.previousGaps lin3e786_fields.rootBottom lin3e716_iter.rearAfter p4 lin3e111_marg.BQ lin3e653_start.horizonX lin3e653_start.horizonY
 lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt
 lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund lin3e729_caller.returnFields rowGrow midLow rowFront botMg lin3e653_find.limitAt
 lin3e653_site.fourthAge.
Theorem occ_bottomU k U y e :
 let C:=rootDate k in let P:=upperP k in
 7<=k -> 12<=C -> C mod 4=1 -> (lin3x05_guard.contact k<=6*4^Z.of_nat P)%Z ->
 Pnx P+36<=y -> y+3*P+12<=limit P -> margin 19 (p4 P) KE 0 y 3 e ->
 exists obj len e',lin3f79_base.StepOKL e obj len e' /\ margin 21 (p4 (Pnx P)) K1 1 (y+2*P+6) 3 e' /\
  den (lin3ya4_occ0.edgeB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P K L12 M X Y Lim A. pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 assert (XE:(lin3e505_pay.exitPay k C (markerAt 2 C)<=6*4^Z.of_nat (upperP k))%Z).
 { unfold lin3h15_e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 destruct (lin3xv5_slot.slot_oneV k C (PeanoNat.Nat.lt_le_incl _ _ K) F L12 M XE) as [Bg Fr]. fold P in Bg.
 pose proof (lin3x05_slot.slots_step k C (PeanoNat.Nat.lt_le_incl _ _ K) F L12 M) as St.
 unfold lin3ya4_occ0.edgeB,lin3e729_slots.slotRuns. fold C P.
 destruct St as (G & a & _ & _ & _ & Es). rewrite Es in Bg |- *.
 unfold lin3i42_link.botOKG in Bg. destruct Bg as (_ & D4 & Ga & Pb & Ch & Rb).
 pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 pose proof (lin3ya4_low0.square6 P _ (regA_PL k 1 ltac:(lia)) (lin3xv5_slot.root_wideV k C (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(lia) XE)) as [B1 B2].
 assert (Big:lin3f27_link.bigGap P (middleFee P (lin3e505_pay.exitPay k C (markerAt 2 C)))).
 { destruct Ga as [_ Gr]. split;[|split;[exact B2|exact Gr]].
   intros q0 Q. pose proof (lin3e707_cost.small_cost (2*P+1) q0 ltac:(lia) Q). exact (Z.le_trans _ _ _ H B1). }
 assert (Lm:limit P<=limit (2*P+1)) by (unfold limit;apply Nat.pow_le_mono_l;lia).
 destruct (lin3f80_f27_link.bottom_word 19 P _ _ y e ltac:(unfold rOK;(clear;lia)) ltac:(unfold rOK;(clear;lia)) ltac:(clear - L976 P;lia) Big
   (word_ok P _ ltac:(clear - L976 P;lia) D4 Pb Ch Rb) ltac:(unfold Pnx in Y;(clear - L976 P Y;lia)) ltac:(clear - L976 Lim Lm P;lia) A) as (o & l & e' & Run & Mg & D).
 exists o,l,e'. split;[exact Run|]. split;[exact Mg|].
 exact (D _).
Qed.
End lin3ya4_rt0.

Module lin3ya4_rt3.
(* Which roots are lin3ya4_rt1.RootAny (a sweep, a law and a reading over any bottom).
   miss_anyB : the missing root (AP < contact < toll) has a law and a reading over any bottom. any_first (First root, seed gap), any_miss (AP < contact <
   toll), any_one (C = 1 mod 4, contact <= AP, every band: merge with contact <= 6 X, middle band included, and the ladder), any_three (C = 3 mod 4,
   contact <= AP, 352 X < 15 A).
   edge8 : the root at C = 3 mod 4 with 15 A <= 352 X, which walks row two once more. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e525_tick lin3e659_bound
 lin3e671_law lin3e699_guard lin3e714_train lin3b1_jump lin3e35_hcr lin3e9_inv lin3e573_order lin3e668_law lin3e259_index lin3e257_measured
 lin3e227_upper lin3xv7_num lin3e774_residue lin3e775_walk lin3xu2_core lin3xu2_row lin3xu2_seed.
Local Notation contact := lin3x05_guard.contact.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation rOK := lin3f10_guard.rOK.
Local Notation readX := lin3ya4_miss2.readX.
Local Notation digit := lin3ya4_miss2.digit.
Local Notation growT := lin3ya4_miss2.growT.
Local Notation growV := lin3ya4_miss2.growV.
Local Opaque rootDate lastTurn valueAt wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ lin3e720_land.slots tollL AP KR lin3e786_switch.secondOut
 lin3e735_fee.middleFee LpN lin3h15_e504_hist.due lin3xt2_walk.leanRearG lin3e716_rear.fall upperP.
Section All.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis (Kz:k=z+7).
Theorem miss_anyB x mg : x<=1 -> rOK mg -> rOK (mg+1) -> lin3ya4_miss0.missing k ->
 exists B f gr,lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B f) /\ P+3<=gr<=4*P+13 /\ readX x mg k B f gr.
Proof.
 intros X01 R0 R1 Ms. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B9).
 pose proof (lin3xx3_cover.floor_ok k K B9) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf).
 assert (Hf:k+5<lin3xx3_cover.ff k) by (unfold lin3xx3_cover.ff;lia).
 pose proof (lin3xx3_cover.below_empty n0 z Kz) as Bl. pose proof (lin3xx3_cover.above_exact_case n0 z Kz) as Ab. pose proof (lin3xx3_cover.toll_empty n0 z Kz) as Te.
 set (f:=lin3xx3_cover.ff k) in *.
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(clear - K;lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
 pose proof Ms as Pr. unfold lin3ya4_miss0.missing in Pr.
 destruct (Nat.eq_dec (C mod 2) 1) as [Odd|Ev].
 2:{ assert (Ev0:C mod 2=0) by (pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
     destruct (Z_le_gt_dec (contact k+8*Z.of_N (LpN f)) (tollL P)) as [H|H].
     - exists (lin3xt2_even.leanB k),(lin3xt2_even.evenFront k),(growV x k). split;[exact (lin3ya6_parts.even_B n0 K Ev0 Ms)|]. split.
       + unfold lin3ya4_miss2.growV. destruct (snd _);lia.
       + exact (lin3ya4_fl2.even_any x k f mg X01 K Fo R0 R1 Ev0 Ms H).
     - exfalso. pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite scaleS in Lf.
       assert (Vm:(2^(8*(Z.of_nat C-1))<=2^(8*Z.of_nat C))%Z) by (apply Z.pow_le_mono_r;lia). pose proof (scale_pos f) as F0.
       pose proof (lin3xx4_even.contact_not_toll_even k (8*Z.of_N (LpN f)) K Ev0 ltac:(clear - BC Ev Ev0 H Kz Lf Pr f;lia) ltac:(clear - BC Ev Ev0 H Kz Lf Pr Rm Uf Vm f;lia) ltac:(change (lin3e223_place.upperP k) with P;(clear - Pr;lia))) as Nt.
       change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia. }
 destruct (lin3xv7_root.root_nums k K Odd) as (_ & _ & M4 & X3 & X0).
 assert (Gt:P+3<=growT x k<=4*P+13) by (unfold lin3ya4_miss2.growT;destruct (rootDate k mod 4=?1);(clear - B9 Pr X01;lia)).
 destruct (Z_le_gt_dec (contact k) (9*scale P)) as [H9|H9].
 2:{ destruct (Z_le_gt_dec (contact k+8*Z.of_N (LpN f)) (tollL P)) as [H|H];[|exfalso;exact (Te Odd (proj2 Pr) H)].
     assert (La:lin3xx3_fall.leanAt k f) by (split;[pose proof (scale_pos P);(clear - Bg H9 LA Pr X3;lia)|exact H]).
     exists (lin3xv9_fall.leanB k),(lin3xv9_fall.exitF k),(growT x k). split;[exact (lin3ya6_miss9.lean_B9 n0 f _ K Odd La)|]. split;[exact Gt|exact (lin3ya4_fl2.read_lean x k f mg X01 K Fo R0 R1 Odd La)]. }
 destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*scale P)) as [H|H].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*scale (P-f)) (512*scale P*scale (P-f)-40*scale P)) as [Hs|Hs];[|exfalso;exact (Bl Odd H Hs)].
   pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps. assert (E:S (S (P-f-1))=S (P-f)) by (clear - B9 H2f Pr f;lia).
   assert (Hx:exists i,i<=P-f-1 /\ onStrip P (S i) (contact k)).
   { apply lin3xv9_cover.strip_find.
     - pose proof (raise_closed 1 P ltac:(clear - B9 Pr;lia)) as Q1. replace (S P-1) with P in Q1 by (clear - B9 E Pr f;lia). rewrite scaleS in Q1. unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. clear - AE Bg E LA Pr Q1 X3 f;lia.
     - rewrite E. pose proof (raise_closed (S (P-f)) P ltac:(clear - B9 BC E Hf Kz Pr f;lia)) as Q1. rewrite scaleS in Q1. replace (S P-S (P-f)) with (P-(P-f)) in Q1 by (clear - E Pr f;lia).
       assert (Sc:(scale (P-(P-f))*scale (P-f)=scale P)%Z) by (rewrite <-scale_add;f_equal;(clear - B9 BC E Hf Kz Pr f;lia)). pose proof (scale_pos (P-f)) as Q.
       apply (Z.mul_le_mono_pos_r _ _ (scale (P-f)) Q).
       assert (Q2:(15*raise P (S (P-f))*scale (P-f)=160*(scale P*scale (P-f))-40*scale P)%Z).
       { replace (15*raise P (S (P-f)))%Z with (5*(3*raise P (S (P-f))))%Z by ring. rewrite Q1. replace (5*(8*(4*scale P-scale (P-(P-f))))*scale (P-f))%Z with (160*(scale P*scale (P-f))-40*(scale (P-(P-f))*scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
       unfold lin3e775_seed.lowStart. clear - B9 BC Bl E H H2f Kz LA Odd Pr Q2 Sc f;lia. }
   destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by (clear - B9 BC E H2f Hf I Kz Pr f;lia). assert (J2:S i+f<=P) by (clear - B9 BC E H2f I Kz Pr f;lia).
   destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
   + exists (lin3xv9_high.highB k i),F1,(2*P+6+x). split;[exact (lin3ya6_miss.high_B n0 i F1 K Odd J1 Ps On)|]. split;[(clear - B9 E Pr X01 f;lia)|exact (lin3ya4_fl2.strip_one x k f mg X01 K Fo R0 R1 i M J1 J2 Ps On)].
   + exists (lin3xv9_high.highB k i),FV,(4*P+13). split;[exact (lin3ya6_miss.high_B n0 i FV K Odd J1 Ps On)|]. split;[(clear - B9 E Pr f;lia)|exact (lin3ya4_fl2.strip_three x k f mg X01 K Fo R0 R1 i M J1 J2 Ps On)].
 - assert (J:k+5+(P-f)<P) by (clear - B9 BC H2f Hf Kz Pr f;lia).
   assert (Dc:lin3xx3_deep.deepFall P f (contact k) \/ ~lin3xx3_deep.deepFall P f (contact k)).
   { unfold lin3xx3_deep.deepFall. destruct (cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
   destruct Dc as [Dy|Dn];[|exfalso;exact (lin3xx1_exact.exact_empty k K Odd (proj2 (proj2 (Ab Odd Pr H9 H Dn))))].
   assert (Fa:lin3xx3_fall.fallAt k f) by (split;[split;[exact Pr|split;[exact H9|(clear - H;lia)]]|exact Dy]).
   exists (lin3xx3_fall.fallB k f),(lin3xv9_fall.exitF k),(growT x k). split;[exact (lin3ya6_miss9.fall_B9 n0 f _ Fo K Odd J Fa)|]. split;[exact Gt|exact (lin3ya4_fl2.read_fall x k f mg X01 K Fo R0 R1 Odd J Fa)].
Qed.
End All.
Section Any.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation A := (12*Z.of_nat P+16+4*contact k)%Z.
Local Notation RootAny := (lin3ya4_rt1.RootAny n0).
Hypotheses (Kz:k=z+7) (Pk:(64<=lin3e83_law.pK k)%Z) (C12:12<=C).
Lemma k7r : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma read_any B f gr : P+3<=gr<=4*P+13 -> readX 0 19 k B f gr -> lin3ya4_rt1.readU B f k (P+3) (4*P+13).
Proof.
 intros Gr Rd U y e Y Lim Fr. destruct (Rd y e ltac:(lia) ltac:(lia) (or_introl Fr)) as (o & l & e' & Run & Mg & D).
 exists o,l,e',(y+gr). split;[exact Run|]. split;[|split;[lia|exact (D _)]].
 unfold lin3f27_link.frontAt. replace (lin3f27_link.fH f) with (digit f 0) by (destruct f;reflexivity).
 exact (lin3i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg).
Qed.
Lemma any_next B f gr : lin3ya4_rear0.RootSweep k (S C) (mk2 C) -> lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B f) -> P+3<=gr<=4*P+13 -> readX 0 19 k B f gr -> RootAny (S C) B f (P+3).
Proof. intros Sw L Gr Rd. split;[right;split;reflexivity|]. split;[exact Sw|]. split;[exact L|exact (read_any B f gr Gr Rd)]. Qed.
Theorem any_first : lin3e695_law.rootFirst k C -> lin3f18_sweep.seedGap k -> exists f,RootAny C (lin3xi2_seed.bottomB k) f 0.
Proof.
 intros First Sg. pose proof k7r as K. destruct (lin3ya4_car3.first_read k K C12) as (f & Bot). exists f. split;[left;split;reflexivity|]. split;[exact (lin3ya4_car3.sweep_first k K Pk First Sg)|]. split.
 - intros B c At. destruct (proj2 (lin3xs4_roots.first_law n0 z Kz f First) B c At) as (edge & Go & Site). exists edge. split;[exact Go|].
   unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.firstR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site. rewrite <-lin3ya4_car3.bottom_slot in Site. exact Site.
 - intros U y e Y Lim Fr. destruct (Bot U y e Y Lim Fr) as (o & l & e' & y' & R & M & W & D). exists o,l,e',y'. split;[exact R|]. split;[exact M|]. split;[lia|exact D].
Qed.
Lemma r19 : rOK 19 /\ rOK (19+1). Proof. unfold lin3f10_guard.rOK. lia. Qed.
Theorem any_miss : lin3ya4_miss0.missing k -> exists B f,RootAny (S C) B f (P+3).
Proof.
 intro Ms. pose proof k7r as K. destruct (miss_anyB n0 z Kz 0 19 ltac:(clear;lia) (proj1 r19) (proj2 r19) Ms) as (B & f & gr & L & Gr & Rd). exists B,f. exact (any_next B f gr (lin3ya4_miss0.sweep_left k K Pk Ms) L Gr Rd).
Qed.
(* the merge root *)
Lemma occ_form f B : C mod 2=1 -> lin3ya6_parts.RootLawB n0 (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 f)) -> B=lin3ya4_occ0.edgeB k -> lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B f).
Proof.
 intros Od L -> U c At. destruct (L U c At) as (dst & R & S1). exists dst. split;[exact R|]. revert S1.
 unfold lin3xt2_prod.rearG,lin3xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 rewrite (lin3x05_slot.mark_odd _ Od). exact (fun S=>S).
Qed.
Theorem any_one : C mod 4=1 -> (contact k<=AP P)%Z -> exists B f,RootAny (S C) B f (P+3).
Proof.
 intros M Cap. pose proof k7r as K. pose proof (lin3xv7_cover.odd_one _ M) as Od. pose proof (lin3ya4_occ0.sweep_occ k K Pk Od Cap) as Sw.
 pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (Z_le_gt_dec (15*A) (352*X)) as [H|H].
 - assert (X6:(contact k<=6*X)%Z) by lia.
   assert (L:lin3ya6_parts.RootLawB n0 (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 F1))).
   { assert (Sc:lin3e41_tow.dP (lin3e257_measured.lowD k 3)=P) by (symmetry;exact (lin3i08_join.root_scale k)).
     pose proof (lin3ya6_k3.contact_pos k (PeanoNat.Nat.lt_le_incl _ _ K) Od) as X1.
     assert (Hc:(15*A<=112*X \/ 112*X<15*A /\ A<8*X+3*Z.of_nat P+12 \/ 8*X+3*Z.of_nat P+12<=A)%Z) by lia.
     destruct Hc as [Q|[Q|Q]].
     - apply (lin3ya6_parts.occ_one_B n0 (PeanoNat.Nat.lt_le_incl _ _ K) M). split;[exact Od|]. split;[exact X1|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. left. exact Q.
     - apply (lin3ya6_midroot.mid_one_B n0 (PeanoNat.Nat.lt_le_incl _ _ K) M). apply (lin3x05_merge.middle_root k (PeanoNat.Nat.lt_le_incl _ _ K) Od). unfold lin3e774_residue.middle,lin3e774_residue.scale,lin3e772_index.chargeAt. rewrite Sc. exact Q.
     - apply (lin3ya6_parts.occ_one_B n0 (PeanoNat.Nat.lt_le_incl _ _ K) M). split;[exact Od|]. split;[exact X1|]. unfold lin3e773_lower.retryBand,lin3e772_index.chargeAt. cbv zeta. rewrite Sc. right. exact (conj Q H). }
   exists (lin3ya4_occ0.edgeB k),F1. split;[right;split;reflexivity|]. split;[exact Sw|]. split;[exact (occ_form F1 _ Od L eq_refl)|].
   intros U y e Y Lim Fr. destruct (lin3ya4_rt0.occ_bottomU k U y e K C12 M X6 Y ltac:(lia) Fr) as (o & l & e' & R & Mg & D). exists o,l,e',(y+2*P+6). split;[exact R|]. split;[exact Mg|]. split;[lia|exact D].
 - assert (Ex:exists j,j<=2 /\ onStrip P j (contact k)) by (destruct (lin3xv7_cover.rung_of n0 z Kz Od Cap ltac:(lia)) as [(_ & O)|(_ & O)];[exists 0|exists 1];(split;[lia|exact O])).
   destruct Ex as (j & J & On). destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & J2). exists (lin3xv7_root.casB k j),F1.
   exact (any_next _ _ (2*P+6+0) Sw (lin3ya6_class.rung_B n0 j F1 (PeanoNat.Nat.lt_le_incl _ _ K) Od J1 Cap On) ltac:(lia) (lin3ya4_occ1.rung_one 0 k 19 ltac:(lia) K (proj1 r19) (proj2 r19) Cap j M J1 J2 On)).
Qed.
Theorem any_three : C mod 4=3 -> (contact k<=AP P)%Z -> (352*X<15*A)%Z -> exists B f,RootAny (S C) B f (P+3).
Proof.
 intros M Cap Lo. pose proof k7r as K. pose proof (lin3xv7_cover.odd_three _ M) as Odd. pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 pose proof (lin3ya4_occ0.sweep_occ k K Pk Odd Cap) as Sw. destruct (lin3xv7_root.root_nums k (PeanoNat.Nat.lt_le_incl _ _ K) Odd) as (Rg & _ & _ & X3 & _). pose proof (proj1 Rg) as Big. destruct r19 as (R0 & R1).
 assert (Go:forall j,j<=2 -> onStrip P j (contact k) -> readX 0 19 k (lin3xv7_root.casB k j) FV (4*P+13) -> exists B f,RootAny (S C) B f (P+3)).
 { intros j J On Rd. destruct (lin3xv7_cover.rung_room n0 z Kz j J) as (J1 & _). exists (lin3xv7_root.casB k j),FV. exact (any_next _ _ (4*P+13) Sw (lin3ya6_class.rung_B n0 j FV (PeanoNat.Nat.lt_le_incl _ _ K) Odd J1 Cap On) ltac:(lia) Rd). }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(Hi & On)|(Hi & On)].
 - destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & J2).
   destruct (Z_le_gt_dec (150*A) (3999*X)) as [H3|H3].
   + assert (W:(150*lin3e772_index.chargeAt P (lin3xu2_core.lowered P 0 (contact k))<=3999*scale P)%Z).
     { assert (E1:lin3xu2_core.lowered P 0 (contact k)=contact k) by (unfold lin3xu2_core.lowered;cbn [lin3xu2_seed.raise];apply Z.sub_0_r). rewrite E1. unfold lin3e772_index.chargeAt. change X with (scale P) in *. lia. }
     exact (Go 0 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 0 M J1 J2 On W)).
   + destruct (lin3xw8_cover.rest_facts k (PeanoNat.Nat.lt_le_incl _ _ K) M ltac:(lia) Cap On) as (L & Ne & Res & Up).
     destruct (lin3xw8b_num.pick7 P _ L Ne Res Up) as [T|[R|R]].
     * exfalso. apply (lin3xx1_cover.cell_thin7_empty k (PeanoNat.Nat.lt_le_incl _ _ K)). split;[exact M|]. split;[split;[lia|exact Hi]|exact T].
     * exact (Go 0 ltac:(clear;lia) On (lin3ya4_occ1.cell_room 0 k 19 ltac:(clear;lia) K R0 R1 Cap M ltac:(clear - J1;lia) On R)).
     * exact (Go 0 ltac:(clear;lia) On (lin3ya4_occ1.cell_take 0 k 19 ltac:(clear;lia) K R0 R1 Cap M ltac:(clear - J1;lia) On R)).
 - destruct (lin3xv7_cover.rung_room n0 z Kz 1 ltac:(lia)) as (J1 & J2).
   exact (Go 1 ltac:(lia) On (lin3ya4_occ1.rung_three 0 k 19 ltac:(lia) K R0 R1 Cap 1 M J1 J2 On (lin3xv7_three.rung_low P 1 (contact k) Rg ltac:(lia) X3 Cap On (le_n _)))).
Qed.
(* the root that walks row two once more *)
Theorem edge8 : C mod 4=3 -> (15*A<=352*X)%Z -> (contact k<=AP P)%Z /\ (0<=contact k)%Z /\ (contact k mod 4=3)%Z /\
 lin3ya6_parts.RootLawAgain n0 (lin3xt2_prod.ofOld n0 (lin3xs4_roots.occR n0 lin3f27_link.FE)) /\
 lin3xt2_prod.RootLawG n0 (S C) (lin3xt2_prod.mkG (S C) (mk2 C) (lin3ya4_occ0.edgeB k) lin3f27_link.FE).
Proof.
 intros M Hl. pose proof k7r as K. pose proof (lin3xv7_cover.odd_three _ M) as Odd. destruct (lin3xv7_root.root_nums k (PeanoNat.Nat.lt_le_incl _ _ K) Odd) as (_ & _ & _ & X3 & X0).
 pose proof (proj2 (proj2 (lin3ya6_k3.three_price k (PeanoNat.Nat.lt_le_incl _ _ K) M Hl))) as XA. change (contact k<=AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z in XA. rewrite lin3i08_join.root_scale in XA.
 pose proof (lin3xx6_cover.occ_threeE_B n0 (PeanoNat.Nat.lt_le_incl _ _ K) M Hl) as L. split;[exact XA|]. split;[exact X0|]. split;[exact X3|]. split;[exact L|].
 intros U1 c At. destruct (L _ _ c (lin3ya6_again.any_again k U1 (PeanoNat.Nat.lt_le_incl _ _ K) M (lin3x05_one.root_large k (PeanoNat.Nat.lt_le_incl _ _ K))) (lin3ya6_parts.root_bare n0 U1 c At)) as (dst & R & S1). exists dst. split;[exact R|].
 revert S1. unfold lin3xt2_prod.rearG,lin3xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 rewrite (lin3x05_slot.mark_odd _ Odd). exact (fun X=>X).
Qed.
End Any.
End lin3ya4_rt3.

Module lin3ya4_again1.
(* A leaning row two under the root that walks it once more (C = 3 mod 4, 15 A <= 352 X), marker 0 of row two saved or gone, for every rear stop.
   root_again : from the root over B to the site over B1, for any lin3ya6_three.again k B B1. head_again : the head: rear stop, the root's one gap, then
   row two read as any map F1 (ReadTwo), slack sl for the rows above. cross_lean, head_lean : row two leaning. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation Pass := lin3xu8_entry.Pass.
Local Notation upperP := lin3e223_place.upperP.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation limit := lin3e714_train.limit.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation none := lin3ya4_prop.none.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt
 lin3e671_law.rootDate lin3e566_law.thirdValue lin3e554_source.initialUpper.
Section Again.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation A := (12*Z.of_nat P+16+4*lin3x05_guard.contact k)%Z.
Local Notation FE := lin3f27_link.FE.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis M3 : C mod 4=3.
Hypothesis Hl : (15*A<=352*X)%Z.
Lemma k7a : 7<=k. Proof. clear -Kz. lia. Qed.
Definition lateTail (F1:list run->list run) (TD:lin3x48_gstop.tdT) := lin3ya4_rt1.overTail k (S C) (lin3ya4_occ0.edgeB k) F1 TD.
Theorem root_again B B1 c : lin3ya6_three.again k B B1 -> lin3xi2_seed.atRootB n B c -> exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3ya4_rear0.rearOf k (S C) (mk2 C) (lin3ya4_occ0.edgeB k B1)) dst.
Proof.
 intros Ag At. destruct (lin3ya4_rt3.edge8 n0 z Kz M3 Hl) as (_ & _ & _ & L & _). destruct (L B B1 c Ag At) as (dst & R & S1). exists dst. split;[exact R|].
 revert S1. unfold lin3xt2_prod.rearG,lin3xt2_prod.ofOld,lin3xs4_roots.occR. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rF].
 rewrite (lin3x05_slot.mark_odd _ (lin3xv7_cover.odd_three _ M3)). exact (fun S=>S).
Qed.
(* the root's one gap over any rear (lin3ya4_occ0.gap_read has row two's own form there) *)
Lemma gap_any T y s : (0<=lin3x05_guard.contact k)%Z -> (lin3x05_guard.contact k mod 4=3)%Z -> Pnx P+36<=y -> y+8*P+40<=limit P -> lin3f17_row.rowAt 19 P false y 3 s ->
 exists obj len e',lin3f79_base.StepOKL s obj len e' /\ lin3f27_link.frontAt 21 (Pnx P) FE (S y) e' /\ den (lin3ya4_occ0.edgeB k T) 0inf=obj (den T 0inf).
Proof.
 intros X0 X3 Y Lim H. pose proof k7a as K. destruct (lin3xv7_slot.slot_edge k (PeanoNat.Nat.lt_le_incl _ _ K) M3 X0 X3 Hl) as (m & G & Sl & G3 & Gb). pose proof (lin3xe3_root.big_up k (PeanoNat.Nat.lt_le_incl _ _ K)) as Big.
 set (Q:=Pnx P) in *. pose proof (lin3e707_cost.small_cost P y ltac:(lia) ltac:(unfold lin3e714_train.limit in Lim;lia)) as S0.
 assert (Mono:(lin3e93_sweep.p4 P<=lin3e93_sweep.p4 Q)%Z) by (apply lin3x11_debris.p4_mono;unfold Q,Pnx;(clear - Big;lia)). pose proof (lin3e714_train.big_price P ltac:(lia)) as X1.
 pose proof (lin3f23_read.lift_any 19 (lin3e93_sweep.p4 P) Q lin3e93_sweep.KE 0 y 3 s ltac:(unfold lin3f10_guard.rOK;lia) (lin3f27_link.p4_nonneg P) ltac:(lia) H) as H1.
 destruct (lin3e714_step.bank_marker (19+1) (lin3e93_sweep.p4 Q) lin3e93_sweep.KE 0 y 3 s G ltac:(clear;lia) ltac:(clear - Mono Q S0;lia) ltac:(clear - Mono Q X1;lia) ltac:(unfold Q,Pnx in Y;(clear - Big Y;lia)) ltac:(discriminate) H1 ltac:(cbn [lin3e123_tg.mkGc];(clear - Gb Q S0;lia)) ltac:(clear - Gb Q;lia)) as (a & E & V).
 rewrite G3 in V. do 2 eexists. exists a. split;[exact (lin3xu3_core.itemX 0 s (lin3e136_foldv.VW (lin3e131_foldw.WM G)) a E)|]. split.
 - unfold lin3f27_link.frontAt. exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) V).
 - unfold lin3ya4_occ0.edgeB. rewrite Sl. reflexivity.
Qed.
(* what the child needs of row two there *)
Definition ReadTwo (F1:list run->list run) gr fr3 : Prop :=
 forall U y e,4*P+44<=y -> y+8*P+39<=limit P -> lin3f27_link.frontAt 21 (Pnx P) FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3f27_link.frontAt 22 (Pnx (Pnx P)) fr3 y' e' /\ y+P+2<=y'<=y+gr /\ den (F1 U) 0inf=obj (den U 0inf).
Local Notation gmax := (finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+7*P+24).
Theorem head_again F1 gr fr3 sl TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> C+4<=lastTurn k ->
 ReadTwo F1 gr fr3 -> gr+sl<=gmax -> lin3ya4_car0.HeadS none none sl n (lateTail F1 TD) hh (6*P+18) cb 22 fr3.
Proof.
 intros C0 Pass Cq3 Two Gr. destruct (lin3ya4_rt3.edge8 n0 z Kz M3 Hl) as (_ & Y0 & Y3 & _). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 refine (lin3zg_head.head_two n0 z Kz (S C) (mk2 C) (P+3) 1 1 (P+2) gr sl (fun U=>lin3ya4_occ0.edgeB k (F1 U)) F1 FE 22 fr3 TD hh cb (or_intror (conj eq_refl eq_refl)) C0 Pass Cq3 _ ltac:(unfold lin3f10_guard.rOK;(clear;lia)) _ ltac:(clear;lia) ltac:(clear -Gr E2;lia)).
 - intros U y e Y Yh H. destruct (gap_any (F1 U) y e Y0 Y3 Y Yh H) as (o & l & e' & Run & M & D). exists o,l,e',(S y). split;[exact Run|]. split;[exact M|]. split;[clear;lia|exact D].
 - intros U y e Y Yh H. destruct (Two U y e ltac:(clear -Y E2;lia) ltac:(clear -Yh;lia) H) as (o & l & e' & y' & Run & M & W & D). exists o,l,e',y'. split;[exact Run|]. split;[exact M|]. split;[clear -W;lia|exact D].
Qed.
Lemma raised_here : raisedOK k 0.
Proof.
 pose proof k7a as K. apply (lin3ya6_gone.raised_two k (PeanoNat.Nat.lt_le_incl _ _ K) M3).
 - pose proof (lin3xv5_cover.Big n0 z Kz) as B. lia.
 - pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0. clear - Hl;lia.
Qed.
(* room for one row two walked at most P turns *)
Lemma room_two y gr : y+8*P+39<=limit P -> gr<=4*Pnx P+13 -> y+(rM k 0-rU k 0)*(Pnx P+3)+2*rM k 0+gr<=limit (Pnx P).
Proof.
 intros Yhi Gr. destruct (lin3zg_head.final_low n0 z Kz) as (MP & F976). change (rM k 0) with (S (finalK k)). pose proof (Nat.mul_le_mono_r (S (finalK k)-rU k 0) P (Pnx P+3) ltac:(lia)) as Q.
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). unfold lin3e714_train.limit in *. rewrite !Nat.pow_2_r in *. rewrite E2 in *. clear -Q MP F976 Yhi Gr. nia.
Qed.
Theorem read_lean : lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> ReadTwo (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+4*Pnx P+10) (lin3xv4_link.leanFront x).
Proof.
 intros Lf Far U y e Y Yhi Fr. pose proof k7a as K. pose proof (room_two y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct (lin3zg_head.final_low n0 z Kz) as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 destruct (lin3ya4_again0.lean_raised k 0 K ltac:(clear - K;lia) 21 y e Lf raised_here ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(clear - F976 Far Y;lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;(clear - Rm;lia)) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. change (rU k 0) with x in Mg,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
Lemma sweep_here : lin3ya4_rear0.RootSweep k (S C) (mk2 C).
Proof. pose proof k7a as K. exact (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k (PeanoNat.Nat.lt_le_incl _ _ K)) (lin3xv7_cover.odd_three _ M3) (proj1 (lin3ya4_rt3.edge8 n0 z Kz M3 Hl))). Qed.
(* Row two leaning: the crossing and the head. *)
Theorem cross_lean TD : lin3ya4_rear0.RearLaw n TD -> lin3xv4_state.LeanF k 0 -> lin3ya4_gen.SiteG n (lateTail (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean) TD).
Proof.
 intros Law Lf. pose proof k7a as K. exact (lin3zg_head.cross_two n _ (fun U=>lin3ya4_rear0.rearOf k (S C) (mk2 C) (lin3ya4_occ0.edgeB k (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean U))) TD (fun U c=>lin3xv4_two.lean_two n0 U c (PeanoNat.Nat.lt_le_incl _ _ K) Lf) (fun U root=>root_again _ _ root (lin3ya6_lean.lean_again n0 z Kz (Nat.lt_le_incl _ _ Z1) U Lf)) Law).
Qed.
Theorem head_lean TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD (S C) (mk2 C) hh cb -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 ->
 lin3w37_chain.childHeadX none none n (lateTail (lin3xv4_state.erowB k 0 true lin3xv4_state.Lean) TD) hh (6*P+18) cb 22 (lin3xv4_link.leanFront x).
Proof.
 intros C0 Read Lf Far. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 exact (lin3zg_head.head_none _ _ _ _ _ _ _ (head_again _ _ _ 0 TD hh cb C0 Read Cq (read_lean Lf Far) ltac:(change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with x in *;replace (S (finalK k)-x) with (S (finalK k-x)) by lia;unfold Pnx;lia))).
Qed.
End Again.
End lin3ya4_again1.

Module lin3ya4_ltwo.
(* Row two one call later: one date more in a kept row (keep_more, guards_more). lin3ya4_ltwo15 has the kinds of row two. *)
(* one date more in a kept row *)
Import Individual62 lin3r_rules lin3e20_zone lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e437_six
 lin3e554_source lin3e573_order lin3e570_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e716_iter lin3e786_switch lin3f27_link
 lin3ya4_late.
Local Opaque rootDate valueAt wideMarker horizonX initialUpper upperP lin3e594_prefix.passGaps tollL rearAfter.
Theorem keep_more d r u t : lin3e664_prefix.viable d r -> 1<=t -> lin3f57_rear.shortKeep d r u t -> 0<wideMarker d r (u+t) -> lin3f57_rear.shortKeep d r u (S t).
Proof.
 intros V T ((i & Li) & Du & Fi & Fo & Mk & Hs) W. unfold lin3f57_rear.shortKeep. split;[exact (ex_intro _ i Li)|]. split;[exact Du|]. split;[exact Fi|]. split;[exact Fo|]. split;[exact Mk|].
 pose proof (proj2 (Hs 0 ltac:(lia))) as H0. cbn [savedCount] in H0. rewrite Nat.add_0_r in H0.
 refine (lin3f58_keep.markers_from_last d r u (S t) i V Li (lin3i49_form.retreat_two i) Fo H0 _). intros _. replace (u+S t-1) with (u+t) by lia. exact W.
Qed.
Theorem guards_more d r u t : lin3e725_tag.plainRow d r -> lin3e318_three.rapid d -> 1<=t -> lin3f57_rear.shortKeep d r u (S t) -> lin3f26_generic.row_guards d r u (u/2) t -> lin3f26_generic.row_guards d r u (u/2) (S t).
Proof.
 intros Pl Rp T ((i & Li) & Du & Fi & Fo & Mk & Hs) G a A. destruct (Nat.eq_dec a t) as [->|N];[|exact (G a ltac:(lia))]. cbv zeta.
 destruct (Hs t A) as (H0 & H2). split;[exact H0|]. split;[exact H2|].
 split;[exact (lin3e716_iter.keep_later d r u (u/2) i (proj1 Pl) Li Rp Du ltac:(apply Nat.Div0.div_le_upper_bound;lia) Fi Fo Mk t)|].
 destruct t as [|t];[inversion T|]. cbn [savedCount]. replace (u+S t) with (S (u+t)) by lia. exact (lin3e725_tag.emitted_tags d r (u+t) Pl).
Qed.
Section Two.
Local Opaque finalCall.
End Two.
End lin3ya4_ltwo.

Module lin3ya4_ltwo15.
(* The kinds of row two one call later (lin3ya4_late.TwoLate), behind an occupied root at C = 3 mod 4 of any price up to 15 X.
   odd_late : unpaid, x odd (both residues); low_late : unpaid, x = 2 mod 4; tight_late : paid with a full first turn (lin3w24_tight.endsPaid, 2(8k+64)
   <= x). The marker at the date S finalCall C is saved or gone (lin3xu0_state.raisedOK k 0, by lin3ya6_gone.raised_two); neither case is asked for. *)
Import Individual62 lin3r_rules lin3e20_zone lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e221_loop lin3e223_place lin3e227_upper lin3e437_six
 lin3e554_source lin3e573_order lin3e570_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e716_iter lin3e786_switch lin3f27_link
 lin3ya4_late lin3ya4_ltwo.
Local Opaque rootDate valueAt wideMarker horizonX initialUpper upperP lin3e594_prefix.passGaps tollL rearAfter savedCount.
Local Notation finalK k := (finalCall (rootDate k)).
Local Notation contact15 k := (lin3x05_guard.contact k<=15*4^Z.of_nat (upperP k))%Z.
Local Transparent savedCount.
Section Two.
Local Opaque finalCall.
Variables (n z:nat).
Local Notation k := (level n).
Local Notation d := (secondD k).
Local Notation r := (initialUpper k).
Local Notation x := (horizonX k).
Local Notation F0 := (finalK k).
Hypothesis Kz : k=z+7.
Hypothesis C16 : 16<=rootDate k.
Hypothesis M : rootDate k mod 4=3.
Hypothesis X15 : contact15 k.
Lemma l7 : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma raised : lin3xu0_state.raisedOK k 0.
Proof. apply (lin3ya6_gone.raised_two k (PeanoNat.Nat.lt_le_incl _ _ l7) M C16). pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP k)) ltac:(clear;lia)). clear -H X15. lia. Qed.
(* the unpaid row from S x, any slot *)
Theorem unpaid_late v : x+4<=F0 -> lin3f26_generic.row_guards d r (S x) (S x/2) (F0-x) -> lin3f56_lean.clearOK d r (S x) -> lin3f57_rear.shortKeep d r (S x) (F0-x) -> lin3w24_slot.slotOK (Pnx (upperP k)) v ->
 (forall U,secondOut k (S (rootDate k)) U=rowRuns d r (S x) (S (finalCall (S (rootDate k)))) v U) -> TwoLate n (21+botMg v)%Z (botFront FE v).
Proof.
 intros T4 Gd Cl Kp Sl Out. pose proof l7 as K. pose proof (lin3e725_tag.plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pl. pose proof (lin3xu0_row.row_rapid k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -K;lia)) as Rp. change (lin3xu0_row.rD k 0) with d in Rp.
 assert (C12:12<=rootDate k) by (clear -C16;lia).
 pose proof (lin3x05_slot.final_next (rootDate k) C12 M) as Fn.
 assert (G0:Rewind k (S x) (F0-x) 0) by (apply (rewind_row k K);[clear;lia|clear -T4;lia|exact Gd]).
 assert (G1:Rewind k (S x) (S (F0-x)) (S F0)).
 { destruct raised as [Sv|Sp].
   - assert (W:0<wideMarker d r (S x+(F0-x))) by (replace (S x+(F0-x)) with (S F0) by (clear -T4;lia);exact (lin3xu0_state.saved_pos k 0 (S F0) (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -K;lia) ltac:(clear -T4;lia) Sv)).
     pose proof (keep_more d r (S x) (F0-x) (proj1 Pl) ltac:(clear -T4;lia) Kp W) as Kp1.
     pose proof (rewind_row k K (S x) (S (F0-x)) ltac:(clear;lia) ltac:(clear;lia) (guards_more d r (S x) (F0-x) Pl Rp ltac:(clear -T4;lia) Kp1 Gd)) as R.
     unfold Rewind in *. cbv zeta in *. intros w s Q L. apply (R w s Q). clear -L. lia.
   - destruct Kp as (_ & _ & _ & Fo & Mk & _). refine (late_gone k K (S x) (F0-x) 0 (S F0) _ _ _ _ _ G0 Fo Mk Cl Sp);clear -T4;lia. }
 apply (late_two n z (S x) v (S F0) Kz C12 M);[clear;lia|exact (le_n _)|clear -T4;lia|exact (le_n _)| |exact Sl|].
 - replace (S F0-S x) with (F0-x) by (clear;lia). exact G1.
 - intro U. rewrite Out,Fn. reflexivity.
Qed.
Theorem low_late : lin3x04_dec.lowDec k -> TwoLate n (21+botMg (lin3v18_second.spentFields k))%Z F1.
Proof.
 intro Ld. destruct (lin3x04_dec.low_guard_dec n z Kz Ld) as (G & Fr). pose proof Ld as (M4 & Tl & T4 & Wx & Cl & Kp).
 assert (T4':x+4<=F0) by (clear -T4;lia).
 assert (Ev:x mod 2=0) by (clear -M4;pose proof (Nat.div_mod x 4 ltac:(lia));pose proof (Nat.div_mod x 2 ltac:(lia));pose proof (Nat.mod_upper_bound x 2 ltac:(lia));lia).
 unfold lin3f55_rows.rowGuard2 in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & G6 & _ & _ & G9 & _). unfold rowFront in Fr. rewrite Nat.sub_succ in G6.
 assert (Ea:exists a,S F0-S x=S a) by (exists (F0-x-1);clear -T4;lia). destruct Ea as (a & Ea). rewrite Ea in G9,Fr. cbn [midFront] in G9,Fr.
 rewrite <-Fr. apply unpaid_late;[exact T4'|exact G6|exact Cl|exact Kp|left;exact G9|].
 intro U. exact (lin3v18_second.second_low_even k (S (rootDate k)) U Tl Ev).
Qed.
Theorem odd_late : lin3xt3_two.oddTwo k -> TwoLate n (21+botMg (lin3w36_row.crossOf d r x))%Z (if x mod 4 =? 1 then FV else F1).
Proof.
 intro O. destruct (lin3xt3_two.odd_row n z Kz O) as (i & Li & R & A & Rp & Ln & Mk & Hr & Du & Cl & Fund).
 destruct (lin3xt3_two.odd_guard n z Kz O FE) as (G & Fr). destruct O as (Tl & Od & Ok & T4 & Big & Pd & Ma & Mb). destruct (Ok Od) as (Cap & Lay).
 assert (X9:9<=x) by (clear -Big;lia). assert (J:S x<S F0) by (clear -T4;lia). assert (Last:0<wideMarker d r (S F0-1)) by (rewrite Nat.sub_succ,Nat.sub_0_r;exact Mb).
 assert (Keep:lin3f57_rear.shortKeep d r (S x) (S F0-S x) /\ lin3f26_generic.row_guards d r (S x) (S x/2) (S F0-S x) /\ savedCount d r (S x) (S x/2) (S F0-S x)=wideMarker d r (S F0-1)) by (eapply lin3w36_row.low_keep;eassumption). destruct Keep as (Kp & Gd & _). rewrite Nat.sub_succ in Kp,Gd.
 unfold rowFront in Fr. assert (Ea:exists a,S F0-S x=S a) by (exists (F0-x-1);clear -T4;lia). destruct Ea as (a & Ea).
 assert (Sl:lin3w24_slot.slotOK (Pnx (upperP k)) (lin3w36_row.crossOf d r x)).
 { destruct G as [G|G].
   - left. unfold lin3f55_rows.rowGuard2 in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & G9 & _). rewrite Ea in G9. exact G9.
   - right. unfold lin3w07_rowp.rowGuardP in G. cbv zeta in G. destruct G as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & G9 & _). exact G9. }
 rewrite Ea in Fr. cbn [midFront] in Fr. rewrite <-Fr. apply unpaid_late;[exact T4|exact Gd|exact Cl|exact Kp|exact Sl|].
 intro U. rewrite (lin3v18_second.second_low_odd k (S (rootDate k)) U Tl Od);[reflexivity| |exact Cap|].
 - rewrite (lin3x05_slot.final_next (rootDate k) ltac:(clear -C16;lia) M). clear -T4. lia.
 - intros _. exact (Lay ltac:(clear -T4;lia)).
Qed.
(* the paid row two with a full first turn *)
Theorem tight_late : secondToll k=true -> 5<=S (F0-x) -> lin3w24_tight.endsPaid k (rootDate k) -> 2*(8*k+64)<=x -> TwoLate n (21+botMg (lin3e729_caller.returnFields d r x))%Z (botFront FE (lin3e729_caller.returnFields d r x)).
Proof.
 intros Tl T5 (A & B & E) Bg. pose proof l7 as K. assert (C12:12<=rootDate k) by (clear -C16;lia). pose proof (lin3x05_slot.final_next (rootDate k) C12 M) as Fn.
 assert (G1:Rewind k x (S (S F0-x)) (S F0)).
 { destruct raised as [Sv|Sp].
   - pose proof (lin3w24_tight.paid_layers k (S F0) K A B Sv ltac:(clear -T5;lia)) as Ly. cbv zeta in Ly. replace (S F0-x) with (S (F0-x)) in Ly|-* by (clear -T5;lia).
     pose proof (rewind_layers k K x (F0-x) (le_n _) Ly) as R. unfold Rewind in *. cbv zeta in *. intros w s Q L. apply (R w s Q). clear -L. lia.
   - pose proof (lin3w24_tight.paid_layers k F0 K A B E ltac:(clear -T5;lia)) as Ly. cbv zeta in Ly. assert (Ea:exists a,F0-x=S a) by (exists (F0-x-1);clear -T5;lia). destruct Ea as (a & Ea). rewrite Ea in Ly.
     replace (S F0-x) with (S (S a)) by (clear -Ea;lia).
     destruct (lin3e726_cap.second_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V Rap]. assert (At:(lin3e9_unit.AP (dP d)<tollL (dP d))%Z) by exact (proj1 (proj2 (proj2 (proj2 (proj2 Rap))))).
     refine (late_gone k K x (S (S a)) 0 (S F0) (le_n _) _ _ _ _ (rewind_layers k K x a (le_n _) Ly) (proj1 (lin3e663_drift.reached_bar d r x (x/2) (le_n _) _)) (lin3e695_low.second_marks k x (PeanoNat.Nat.lt_le_incl _ _ K) (lin3e653_start.computed_second k (PeanoNat.Nat.lt_le_incl _ _ K))) _ Sp);[clear -Ea T5 Bg B At;lia..|].
     exact (proj1 (lin3h95_scale.second_lean d r k x (PeanoNat.Nat.lt_le_incl _ _ K) (lin3xu0_row.row_size k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -K;lia)) (lin3xu0_row.row_lam k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -K;lia)) (lin3xu0_row.row_kap k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -K;lia)) (lin3e725_tag.plain_second k (PeanoNat.Nat.lt_le_incl _ _ K)) Rap Bg)). }
 apply (late_two n z x _ (S F0) Kz C12 M);[exact (le_n _)|clear;lia|clear -T5;lia|exact (le_n _)|exact G1|exact (lin3w24_tight.second_slot k K)|].
 intro U. unfold secondOut. rewrite Tl. unfold lin3e720_second.secondTail. cbv zeta. rewrite Fn. unfold rowRuns,lin3e766_roll.afterPasses. replace (S (S F0)-x) with (S (S F0-x)) by (clear -T5;lia).
 replace (savedCount d r x (x/2) (S (S F0-x))) with (wideMarker d r (S F0)) by (cbn [savedCount];f_equal;clear -T5;lia).
 unfold lin3e730_pass.rowBase,lin3e729_slots.oldSlots. reflexivity.
Qed.
End Two.
End lin3ya4_ltwo15.

Module lin3ya4_cover4.
(* Row two read one call later, behind the occupied root at C = 3 mod 4 with contact <= 15 X (late_kinds): any good row two that does not carry is a
   lin3ya4_late.TwoLate. *)
Import lin3r_rules lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover.
Local Notation rU := lin3xu0_row.rU.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation contact := lin3x05_guard.contact.
Local Notation upperP := lin3e223_place.upperP.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
(* below 472/15 X the contact is under the ceiling AP *)
Local Opaque lin3e671_law.rootDate lin3e9_unit.AP.
Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis K4 : k mod 4=0.
(* Any good row two that does not carry can be read one call later. *)

Theorem late_kinds : Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> 16<=C -> C mod 4=3 -> (contact k<=15*X k)%Z -> exists mg fr3,(22<=mg<=23)%Z /\ lin3ya4_late.TwoLate n mg fr3.
Proof.
 intros G Nc Far C16 M X15. pose proof (k7d n0 z Kz) as K.
 assert (Rg:forall v,(22<=21+lin3f27_link.botMg v<=23)%Z) by (intro v;pose proof (lin3f27_fold.botMg_bound v);lia).
 destruct (kindOf k 0) eqn:E.
 - destruct (lin3xw1_two.two_paid k K G Far E) as (St & _ & E5 & Ep & _ & Bg). do 2 eexists. split;[|exact (lin3ya4_ltwo15.tight_late n z Kz C16 M X15 St E5 Ep Bg)]. exact (Rg _).
 - exfalso. unfold kindOf in E. destruct (_ =? _);[discriminate|]. destruct (_ <=? _)%Z;[discriminate|]. destruct (Nat.odd _);[discriminate|]. destruct (_ =? 2);discriminate.
 - exfalso. destruct G as (_ & F & _). rewrite E in F. change (rU k 0=rM k 0) in F. lia.
 - do 2 eexists. split;[|exact (lin3ya4_ltwo15.odd_late n z Kz C16 M X15 (lin3xw1_two.two_odd_of k K G Far E))]. exact (Rg _).
 - do 2 eexists. split;[|exact (lin3ya4_ltwo15.low_late n z Kz C16 M X15 (lin3xw1_two.two_low_of k K G Far E))]. exact (Rg _).
 - exfalso. exact (Nc eq_refl).
Qed.
End Kid.
End lin3ya4_cover4.

Module lin3ya4_cover6.
(* The case split on the child's root: First with its seed gap, or not. *)
Import lin3r_rules lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xw1_cover lin3ya4_cover4.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate.
Section Kid.
Variable (n0:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Lemma root_dec : (lin3e695_law.rootFirst k C /\ lin3f18_sweep.seedGap k) \/ ~(lin3e695_law.rootFirst k C /\ lin3f18_sweep.seedGap k).
Proof.
 destruct (lin3xv2_cover.first_dec k C) as [F|F];[|right;tauto].
 destruct (le_dec (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) C+2) (lin3e259_index.markerAt 2 C)) as [L|L];[left;split;[exact F|intros _;exact L]|right;intros (_ & S);exact (L (S F))].
Qed.

End Kid.
End lin3ya4_cover6.

Module lin3yb5_cover.
(* RearS : the child level has a rear stop (lin3ya4_rear0.RearStop). lin3ya4_cover8.rear_all proves it at every child level. *)
Import lin3r_rules lin3e221_loop lin3xu0_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3xw1_cover lin3ya4_cover4.
Local Notation RearStop := lin3ya4_rear0.RearStop.
Local Opaque lin3e671_law.rootDate lin3e9_unit.AP.
Section Parts.
Variable (n0:nat).
(* The stop of the child, as one statement. *)
Local Notation n := (S n0).
Definition RearS : Prop := exists hh cb,RearStop n hh cb.

End Parts.
End lin3yb5_cover.

Module lin3ya4_cover7.
(* The kinds of the child's root. AnyRoot : the root is a lin3ya4_rt1.RootAny. lowRoot : First without its seed gap; full (toll <= contact); even with
   contact <= AP; or C = 3 mod 4 with 15 A <= 352 X (row two walked once more). root_kinds : every root is one of the two. lin3ya4_cover8 and
   lin3ya4_cover11 treat the lowRoot kinds. *)
Import lin3r_rules lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xw1_cover lin3ya4_cover4
 lin3ya4_cover6 lin3yb5_cover.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation rootFirst k := (lin3e695_law.rootFirst k (rootDate k)).
Local Opaque lin3e671_law.rootDate lin3e9_unit.AP lin3e227_upper.tollL.
Definition lowRoot (k:nat) : Prop := (rootFirst k /\ ~lin3f18_sweep.seedGap k) \/ (~rootFirst k /\
 ((tollL (upperP k)<=contact k)%Z \/ (rootDate k mod 2=0 /\ (contact k<=AP (upperP k))%Z) \/ (rootDate k mod 4=3 /\ (15*A k<=352*X k)%Z))).
(* Rows two and up: their facts, and the dates of the three top rows (a theorem: lin3xw9_top.top_dates, k >= 8). *)

Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Hypothesis K4 : k mod 4=0.
(* The root *)
Definition AnyRoot : Prop := exists u B f lo,lin3ya4_rt1.RootAny n0 u B f lo.
Theorem root_kinds : AnyRoot \/ lowRoot k.
Proof.
 pose proof (k7d n0 z Kz) as K. pose proof (lin3ya1_gaps.scale64 k (PeanoNat.Nat.lt_le_incl _ _ K)) as Pk. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & _). unfold lowRoot,AnyRoot.
 destruct (root_dec n0) as [(F & Sg)|N].
 { left. destruct (lin3ya4_rt3.any_first n0 z Kz Pk C12 F Sg) as (f & R). do 4 eexists. exact R. }
 destruct (lin3xv2_cover.first_dec k C) as [F|F];[right;left;split;[exact F|intro Sg;exact (N (conj F Sg))]|].
 destruct (Z_le_gt_dec (tollL P) (contact k)) as [T|T];[tauto|]. destruct (Z_le_gt_dec (contact k) (AP P)) as [XA|XA].
 2:{ left. destruct (lin3ya4_rt3.any_miss n0 z Kz Pk C12 (conj (Z.gt_lt _ _ XA) (Z.gt_lt _ _ T))) as (B & f & R). do 4 eexists. exact R. }
 assert (M:C mod 2=0 \/ C mod 4=1 \/ C mod 4=3) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct M as [M|[M|M]];[tauto|left;destruct (lin3ya4_rt3.any_one n0 z Kz Pk C12 M XA) as (B & f & R);do 4 eexists;exact R|].
 destruct (Z_le_gt_dec (15*A k) (352*X k)) as [H|H];[tauto|]. left. destruct (lin3ya4_rt3.any_three n0 z Kz Pk C12 M XA ltac:(lia)) as (B & f & R). do 4 eexists. exact R.
Qed.

End Kid.
End lin3ya4_cover7.

Module lin3ya4_seed0.
(* Every root of the child over any bottom, the marker an argument.
   RootAt n0 u m B f lo : lin3ya4_rt1.RootAny with any marker m (there m = markerAt 2 C).
   at_any   : a RootAny root is one.   at_full : the full root (toll <= contact, not First).   at_empty : C even, contact <= AP.
   at_first : the First root without its seed gap (lin3f18_sweep.seedGap; with it lin3ya4_rt3.any_first): the turn at date C, which may put back one gap or none, is taken out of the sweep and into the body
              (lin3w14_rewind.rear_shift); the sweep starts at date C+1 with marker wideMarker(C); the bottom is then entered on KE, or on KV one step later (lin3w14_rewind.tightAtC). *)
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e786_switch lin3e136_foldv lin3e131_foldw lin3f10_guard lin3f23_slots lin3f23_read lin3f23_bottom
 lin3f80_f23_bottom lin3e93_sweep lin3e223_place lin3e671_law lin3e668_law lin3e716_fields lin3e786_fields lin3e35_kap lin3e38_lvl lin3e41_tow
 lin3e714_train lin3e720_land lin3e695_law.
Local Notation level := lin3e221_loop.level.
Local Notation frontAt := lin3f27_link.frontAt.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation margin := lin3e714_reserve.margin.
Local Notation KV := lin3e93_sweep.KV.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker lin3e93_sweep.p4 lin3e111_marg.BQ.
Section Bottom.
(* The bottoms of the second and third residue with secondOut replaced by any U. *)
Local Opaque lin3h15_e505_pay.exitPay lin3e549_second.normalGap lin3e27_merge.OGc lin3e9_unit.KR finalCall lin3e557_fields.rootAge
 lin3e288_reserve.save largeGap lin3e720_law.merged lin3e720_land.slots.
Theorem second_bottomBV r X k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in let p:=2*P+3 in
 rOK r -> rOK (r+2) -> (0<=X)%Z -> 7<=k -> 12<=C -> C mod 4=2 ->
 Z.to_nat (r-536870911)+(2*P+39)<=q -> q+p+1<=limit (2*P+1) ->
 margin r X KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+p+3) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P p R0 R2 X0 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 assert (Q1:S q<=limit (2*P+1)) by (unfold p in Lim;lia).
 assert (Q2:S q+p<=limit (2*P+1)) by (unfold p in *;lia).
 destruct (second_facts k C (S q) K F L12 H Q1) as (R & L & Gb & Gr & Pr & Rs).
 fold u P in Gb,Gr,Pr,Rs.
 destruct (merged_word P _ (S q+p) R L Pr Rs Q2) as (Chk & Gp & Rn).
 fold p in Chk,Gp,Rn.
 destruct (lin3w24_slot.word_from_V r X P q s _ _ R0 R2 X0 L Q Lim Gb Gr Chk Gp A) as (a & e & Mk & It & End).
 fold p in End. rewrite Rn in End.
 assert (Mk':vitemV s (VW (WM (largeGap k u)))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[exact End|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (second_phase k C ltac:(clear - K;lia) L12 H). fold u.
 unfold originalRear. fold P. cbn [runsA]. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Theorem third_bottomBV r k U q s :
 let C:=lin3e671_law.rootDate k in let P:=upperP k in
 rOK r -> rOK (r+2) -> 7<=k -> 12<=C -> C mod 4=3 ->
 Z.to_nat (r-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 margin r (p4 P) KV 0 (S q) 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  margin (r+2) (p4 (Pnx P)) K1 1 (q+3*P+7) 3 e /\
  den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros C P R0 R2 K L12 H Q Lim A.
 set (u:=S (finalCall C)).
 pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. fold C in F.
 destruct (lin3i24_root.third_facts k C (PeanoNat.Nat.lt_le_incl _ _ K) F L12 H) as (L & Pair). fold u P in Pair.
 assert (R1:rOK (r+1)) by (unfold rOK in *;lia).
 destruct (lin3w24_slot.pair_from_V r P _ _ q s R0 L Pair Q Lim A) as (obj & len & e & Run & End & Dn).
 exists obj,len,e. split;[exact Run|].
 split;[exact (lin3i06_rear.margin_mono (r+1) (r+2) _ _ _ _ _ _ ltac:(unfold rOK in R0;lia) (lin3f27_link.p4_nonneg _) End)|].
 unfold lin3xi2_seed.bottomB. cbv zeta. fold C. rewrite (lin3i24_root.third_slots k C ltac:(lia) L12 H). fold u.
 unfold lin3e716_fields.originalRear. fold P. exact (Dn _).
Qed.
End Bottom.
(* the bottom of a First root, entered on KE at y or on KV at y+1 *)
Definition arrive k y e : Prop := margin 19 (p4 (upperP k)) KE 0 y 3 e \/ margin 19 (p4 (upperP k)) KV 0 (S y) 3 e.
Theorem bottom_reads k : 7<=k -> 12<=rootDate k -> exists f,forall U y e,Pnx (upperP k)+36<=y -> y+3*upperP k+12<=limit (upperP k) -> arrive k y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx (upperP k)) f y' e' /\ y<=y'<=y+3*upperP k+9 /\ den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf).
Proof.
 intros K C12. pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=upperP k) in L976.
 assert (KEs:forall f,lin3f54_fee.botGuard2 (upperP k) FE (slots k (rootDate k)) -> lin3f27_link.botMg (slots k (rootDate k))=1%Z -> lin3f27_link.botFront FE (slots k (rootDate k))=f ->
  forall U y e,Pnx (upperP k)+36<=y -> y+3*upperP k+12<=limit (upperP k) -> margin 19 (p4 (upperP k)) KE 0 y 3 e ->
  exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ frontAt 21 (Pnx (upperP k)) f y' e' /\ y<=y'<=y+3*upperP k+9 /\ den (lin3xi2_seed.bottomB k U) 0inf=obj (den U 0inf)).
 { intros f Bg Mg Fr U y e Y Lim A.
   destruct (lin3f80_f54_fee.bottom_link2 19 (upperP k) FE _ y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia) Bg
     (lin3f31_ten.botRoom_weak (upperP k) (slots k (rootDate k)) (y-Z.to_nat (19-536870912)) ltac:(lia)) ltac:(lia) A) as (o & l & e' & y' & Run & M & W & D).
   rewrite Mg,Fr in M. exists o,l,e',y'. split;[exact Run|]. split;[exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) M)|].
   split;[lia|]. rewrite lin3ya4_car3.bottom_slot. exact (D U). }
 assert (M4:rootDate k mod 4=0 \/ rootDate k mod 4=1 \/ rootDate k mod 4=2 \/ rootDate k mod 4=3) by (pose proof (Nat.mod_upper_bound (rootDate k) 4 ltac:(lia));lia).
 destruct M4 as [M|[M|[M|M]]].
 - destruct (lin3v22_root.root_guard_zero2 k _ K F C12 M) as (Bg & Mg & Fr). exists FE. intros U y e Y Lim [A|A];[exact (KEs FE Bg Mg Fr U y e Y Lim A)|].
   destruct (lin3w24_slot.slot_from_V 19 (upperP k) _ y e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia))
     ltac:(clear - L976;lia) (or_introl Bg) Y Lim A) as (obj & len & e' & y' & Run & End & W & Dn). rewrite Mg,Fr in End.
   exists obj,len,e',y'. split;[exact Run|]. split;[exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) End)|]. split;[exact W|]. rewrite lin3ya4_car3.bottom_slot. exact (Dn U).
 - destruct (lin3v22_root.root_guard_one2 k _ K F C12 M) as (Bg & Mg & Fr). exists FV. intros U y e Y Lim [A|A];[exact (KEs FV Bg Mg Fr U y e Y Lim A)|].
   pose proof (lin3ya4_car3.bottom_slot k U) as Bs. rewrite (lin3v10_slot.slots_one k _ C12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg. destruct Bg as (_ & _ & Fee).
   destruct (lin3x04_root.bottom_feeV0 19 (upperP k) _ (S y) e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(clear - L976;lia) Fee ltac:(clear - Y;lia) ltac:(clear - L976 Lim;lia) A) as (o2 & l2 & e2 & Run2 & M2 & D2).
   exists o2,l2,e2,(S y+upperP k+3). split;[exact Run2|]. split;[exact (lin3i06_rear.margin_mono (19+1) 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) M2)|]. split;[lia|]. rewrite Bs. exact (D2 _).
 - exists F1. intros U y e Y Lim A. unfold Pnx in Y.
   assert (L2:y+(2*upperP k+3)+1<=limit (2*upperP k+1)) by (unfold limit in *;rewrite Nat.pow_2_r in *;nia).
   assert (R:exists o l e',lin3f79_base.StepOKL e o l e' /\ margin 21 (p4 (Pnx (upperP k))) K1 1 (y+(2*upperP k+3)+3) 3 e' /\ den (lin3xi2_seed.bottomB k U) 0inf=o (den U 0inf)).
   { destruct A as [A|A];[exact (lin3ya4_car3.second_bottomB 19 (p4 (upperP k)) k U y e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) (lin3f27_link.p4_nonneg _) K C12 M ltac:(clear - L976 Y;lia) L2 A)
      |exact (second_bottomBV 19 (p4 (upperP k)) k U y e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) (lin3f27_link.p4_nonneg _) K C12 M ltac:(clear - L976 Y;lia) L2 A)]. }
   destruct R as (o & l & e' & Run & Mg & D). exists o,l,e',(y+(2*upperP k+3)+3). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
 - exists F1. intros U y e Y Lim A.
   assert (R:exists o l e',lin3f79_base.StepOKL e o l e' /\ margin 21 (p4 (Pnx (upperP k))) K1 1 (y+3*upperP k+7) 3 e' /\ den (lin3xi2_seed.bottomB k U) 0inf=o (den U 0inf)).
   { destruct A as [A|A];[exact (lin3xq3_root.third_bottomB 19 (p4 (upperP k)) k U y e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) (lin3f27_link.p4_nonneg _) K C12 M ltac:(clear - Y;lia) ltac:(clear - Lim;lia) A)
      |exact (third_bottomBV 19 k U y e ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(unfold lin3f10_guard.rOK;(clear;lia)) K C12 M ltac:(clear - Y;lia) ltac:(clear - Lim;lia) A)]. }
   destruct R as (o & l & e' & Run & Mg & D). exists o,l,e',(y+3*upperP k+7). split;[exact Run|]. split;[exact Mg|]. split;[lia|exact D].
Qed.
(* ---- a root over any bottom, any marker *)
Local Notation low k := (lin3e257_measured.lowD k 3).
Local Notation due := lin3e504_hist.due.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation P0K := lin3e35_kap.P0K.
Definition RootAt n0 u m B f lo : Prop := let k:=level (S n0) in let C:=rootDate k in
 ((u=C /\ lo=0) \/ (u=S C /\ lo=upperP k+3)) /\ lin3ya4_rear0.RootSweep k u m /\
 lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG u m B f) /\ lin3ya4_rt1.readU B f k lo (4*upperP k+13).
Theorem at_any n0 u B f lo : lin3ya4_rt1.RootAny n0 u B f lo -> RootAt n0 u (mk2 (rootDate (level (S n0)))) B f lo.
Proof.
 intros (Ul & Sw & L & Rd). split;[exact Ul|]. split;[exact Sw|]. split;[exact L|].
 intros U y e Y Lim Fr. destruct (Rd U y e Y Lim Fr) as (o & l & e' & y' & R & M & W & D). exists o,l,e',y'. split;[exact R|]. split;[exact M|]. split;[exact W|exact D].
Qed.
Section Roots.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (Pk:(64<=lin3e83_law.pK k)%Z) (C12:12<=C).
Lemma k7s : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma seed_sweep u m b : lin3e696_law.rootCase k C -> lin3f18_sweep.seedGap k -> lin3e787_seed.seedAt k []=(u,m,b) -> lin3ya4_rear0.RootSweep k u m.
Proof.
 intros Rc Sg Sd. pose proof k7s as K. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm.
 destruct (lin3x04_seed.seed_sweep_pos k [] _ _ b K Lm Rc Sg Sd) as (A & B & D & E).
 split;[exact A|]. split;[exact B|]. split;[exact D|]. split;[exact E|]. intro Ln.
 destruct (lin3w37_seed.seed_sweep_next k [] _ _ b K Ln Rc Sg Sd) as (_ & _ & _ & _ & H & _). exact H.
Qed.
Lemma mono20 X q s f : lin3e714_reserve.margin 20 (p4 (Pnx P)) X f q 3 s -> lin3e714_reserve.margin 21 (p4 (Pnx P)) X f q 3 s.
Proof. exact (lin3i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _)). Qed.
(* Empty *)
Theorem at_empty : lin3e670_initial.rootEmpty k C -> exists B f,RootAt n0 (S C) (S (mk2 C)) B f (P+3).
Proof.
 intro E. pose proof k7s as K. destruct (lin3v15_empty.empty_not_first k C (PeanoNat.Nat.lt_le_incl _ _ K) E) as (NF & NU). pose proof (proj1 E) as Ev.
 assert (M:C mod 4=0 \/ C mod 4=2) by (pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 4 ltac:(lia));lia).
 assert (Sw:lin3ya4_rear0.RootSweep k (S C) (S (mk2 C))).
 { destruct (slots k C) as [[[a G] x] b] eqn:Es. eapply (seed_sweep (S C) (S (mk2 C))).
   - right. right. exact E.
   - intro X. contradiction.
   - unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [X|_];[contradiction|]. rewrite Es. reflexivity. }
 assert (L:forall f,lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (S (mk2 C)) (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k)) f)) by (intros f B c At;exact (proj2 (lin3xs4_roots.void_law n0 z Kz f E) B c At)).
 exists (lin3e729_slots.slotRuns P (lin3v15_empty.emptySlot k)). destruct M as [M|M];[exists FV|exists F1];(split;[right;split;reflexivity|]);(split;[exact Sw|]);(split;[exact (L _)|]);intros U y e Y Lim A.
 - destruct (lin3x04_root.empty_bottom k y e K E C12 M Y ltac:(lia) A) as (o & l & e' & R & Mg & D). exists o,l,e',(y+P+4). split;[exact R|]. split;[exact (mono20 _ _ _ _ Mg)|]. split;[lia|exact (D U)].
 - destruct (lin3x52_root.empty_bottom2 k y e K E C12 M Y ltac:(lia) A) as (o & l & e' & R & Mg & D). exists o,l,e',(y+3*P+7). split;[exact R|]. split;[exact (mono20 _ _ _ _ Mg)|]. split;[lia|exact (D U)].
Qed.
(* Full *)
Theorem at_full : ~rootFirst k C -> lin3e696_last.rootFull k C -> C mod 4=1 \/ C mod 4=3 -> exists B f,RootAt n0 (S C) (mk2 C) B f (P+3).
Proof.
 intros NF Fu M. pose proof k7s as K. pose proof (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K)) as F. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
 assert (Sw:lin3ya4_rear0.RootSweep k (S C) (mk2 C)).
 { eapply (seed_sweep (S C) (mk2 C)).
   - right. left. exact Fu.
   - intro X. contradiction.
   - unfold lin3e787_seed.seedAt. cbv zeta. destruct (lin3e787_seed.first_dec k C) as [X|_];[contradiction|]. destruct (lin3e787_seed.full_dec k C) as [_|X];[reflexivity|contradiction]. }
 set (B0:=fun U=>lin3e716_rear.paidRear (low k) (due k 0) C (mk2 C) (lin3xi2_seed.bottomB k U)).
 assert (L:forall f,lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG (S C) (mk2 C) B0 f)).
 { intros f B c At. destruct (proj2 (lin3xs4_roots.extra_law n0 z Kz f NF Fu) B c At) as (edge & Go & Site). exists edge. split;[exact Go|].
   unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.extraR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site.
   unfold lin3xt2_prod.rearG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB]. unfold B0. cbv beta. rewrite lin3ya4_car3.bottom_slot. exact Site. }
 exists B0. destruct M as [M|M];[exists FV|exists F1];(split;[right;split;reflexivity|]);(split;[exact Sw|]);(split;[exact (L _)|]);intros U y e Y Lim A.
 - destruct (lin3x04_root.seed_paid_L 19 k y e ltac:(clear;lia) K NF Fu ltac:(unfold Pnx in Y;(clear - L976 Y;lia)) ltac:(clear - L976 Lim;lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
   destruct (lin3v22_root.root_guard_one2 k C K F C12 M) as (Bg & _). pose proof (lin3ya4_car3.bottom_slot k U) as Bs. rewrite (lin3v10_slot.slots_one k C C12 M) in Bg,Bs. cbv zeta in Bg,Bs. cbn [lin3f54_fee.botGuard2] in Bg.
   destruct Bg as (_ & _ & Fee).
   destruct (lin3x04_root.bottom_feeV0 19 P _ (y+P+4) e1 ltac:(unfold lin3f10_guard.rOK;(clear;lia)) ltac:(clear - L976;lia) Fee ltac:(clear - L976 Y;lia) ltac:(clear - L976 Lim;lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2,(y+P+4+P+3). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact (mono20 _ _ _ _ M2)|]. split;[lia|]. unfold B0. rewrite D1,Bs. cbn [lin3e729_slots.slotRuns]. rewrite <-D2. reflexivity.
 - destruct (lin3i24_root.third_facts k C (PeanoNat.Nat.lt_le_incl _ _ K) F C12 M) as (L3 & Pair).
   destruct (lin3x04_root.seed_paid_L 19 k y e ltac:(lia) K NF Fu ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o1 & l1 & e1 & Run1 & M1 & D1).
   pose proof (lin3ya4_car3.bottom_slot k U) as Bs. rewrite (lin3i24_root.third_slots k C ltac:(lia) C12 M) in Bs.
   destruct (lin3w41_root.bottom_pairV0 19 P _ _ (y+P+4) e1 ltac:(unfold lin3f10_guard.rOK;lia) L3 Pair ltac:(lia) ltac:(lia) M1) as (o2 & l2 & e2 & Run2 & M2 & D2).
   do 2 eexists. exists e2,(y+P+4+3*P+6). split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run2)|]. split;[exact (mono20 _ _ _ _ M2)|]. split;[lia|]. unfold B0. rewrite D1,Bs. cbn [lin3e729_slots.slotRuns]. rewrite <-D2. reflexivity.
Qed.
(* First without the seed gap: at most one gap is put back in the first turn *)
Local Notation h := (wideMarker (low k) (due k 0) C).
Lemma sweep_past : rootFirst k C -> lin3ya4_rear0.RootSweep k (S C) h /\ h<=mk2 C /\ C<lastTurn k.
Proof.
 intro First. pose proof k7s as K. pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm. destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & Sw).
 set (d:=low k) in *. set (r:=due k 0) in *. set (m:=mk2 C) in *. set (q:=lastTurn k) in *.
 assert (Hm:h<=m) by (destruct Alt as [J|[J _]];fold d r;(clear - J d m r;lia)).
 assert (Case:lin3f18_sweep.seedCase k C m) by (left;split;[exact First|split;reflexivity]).
 destruct (lin3f18_sweep.seed_keep k C m (PeanoNat.Nat.lt_le_incl _ _ K) Case) as [Range Ready]. fold d r in Range,Ready. destruct (lin3e669_origin.bottom_ready k (PeanoNat.Nat.lt_le_incl _ _ K)) as [V A].
 assert (Gen:forall t,0<wideMarker d r (C+t) -> lin3e719_rewind.sweepable k (S C) h t).
 { intros t Pt. assert (Pos:forall a,a<=t -> 0<wideMarker d r (C+a)).
   { intros a Le. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.drift d r (C+a) 0 (t-a) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I.
     replace (C+a+(t-a)) with (C+t) in I by lia. lia. }
   intros a J. cbv zeta. fold d r. rewrite <-(lin3w14_rewind.saved_shift d r C m a). replace (S C+a) with (C+S a) by lia.
   split;[exact (Pos (S a) ltac:(lia))|]. split;[|split;[exact (Ready (S a))|]].
   - cbn [lin3e716_iter.savedCount]. destruct (Ready a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d r (C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(clear - J;lia)) as Zz. rewrite (Nat.add_succ_r C a) in Zz |- *. lia.
   - cbn [lin3e716_iter.savedCount]. rewrite Nat.add_succ_r. exact (lin3e718_law.previous_valid k (C+a) (PeanoNat.Nat.lt_le_incl _ _ K)). }
 split;[|split;[exact Hm|exact Cq]]. split;[lia|]. pose proof (lin3f16_older.last_small k) as Ls.
 assert (C1:S C<q). { pose proof (lin3e696_room.room_past k C (PeanoNat.Nat.lt_le_incl _ _ K) (lin3e671_law.root_date k (PeanoNat.Nat.lt_le_incl _ _ K))) as Rm. pose proof (proj1 (lin3e699_bound.turn_spec k (PeanoNat.Nat.lt_le_incl _ _ K))) as Ts. fold q in Ts. lia. }
 split;[exact C1|]. split;[lia|]. split.
 - fold q. replace (S (q-S C)) with (q-C) by lia. exact Sw.
 - fold q. intro Ln. replace (S (S q-S C)) with (S q-C) by lia. apply Gen. replace (C+(S q-C)) with (S q) by (clear - C1 q;lia). exact Ln.
Qed.
Theorem at_first : rootFirst k C -> ~lin3f18_sweep.seedGap k -> exists B f,RootAt n0 (S C) h B f (P+3).
Proof.
 intros First Ng. pose proof k7s as K. assert (Near:mk2 C<h+2) by (apply Nat.nle_gt;intro Q;apply Ng;unfold lin3f18_sweep.seedGap;cbv zeta;intros _;exact Q). pose proof (lin3w23_marker.last_marker k (PeanoNat.Nat.lt_le_incl _ _ K) Pk) as Lm. destruct (lin3w14_rewind.root_sweep k K Lm First) as (Cq & Mb & H & Alt & Keep & G & _).
 destruct (sweep_past First) as (Sw & Hm & _). destruct (bottom_reads k K C12) as (f & Bot).
 set (B0:=fun U=>lin3e716_rear.putRear (low k) (due k 0) C (mk2 C) (lin3xi2_seed.bottomB k U)).
 exists B0,f. split;[right;split;reflexivity|]. split;[exact Sw|]. split.
 - intros B c At. destruct (proj2 (lin3xs4_roots.first_law n0 z Kz f First) B c At) as (edge & Go & Site). exists edge. split;[exact Go|].
   unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.firstR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site. rewrite <-lin3ya4_car3.bottom_slot in Site.
   unfold lin3xt2_prod.rearG. cbn [lin3xt2_prod.gU lin3xt2_prod.gH lin3xt2_prod.gB]. rewrite lin3w14_rewind.rear_shift in Site. replace (S (lastTurn k-S C)) with (lastTurn k-C) by lia. exact Site.
 - intros U y e Y Lim A. pose proof (proj1 (regPL k 1 ltac:(lia))) as L976. change (976<=P) in L976.
   assert (Mp:mk2 C+20<=P) by (assert (Pf:P=4*(2*P0K k+2)+8) by reflexivity;clear -Pf Mb L976;lia).
   destruct (lin3w14_rewind.strip_last_c 19 k C (mk2 C) y e ltac:(lia) K (le_n _) H Alt Keep G ltac:(unfold Pnx in Y;lia) ltac:(lia) A) as (o & l & e1 & Run & End & I).
   destruct (Bot U (y+P+3+(mk2 C-h)) e1 ltac:(lia) ltac:(lia) ltac:(destruct End as [End|[_ End]];[left;exact End|right;exact End])) as (o2 & l2 & e2 & y2 & Run2 & M2 & W2 & D2).
   exists (fun x=>o (o2 x)),(l+l2),e2,y2. split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Run2)|]. split;[exact M2|]. split;[lia|]. unfold B0. rewrite I,D2. reflexivity.
Qed.
End Roots.
End lin3ya4_seed0.

Module lin3ya4_three3.
(* Root and row two of the child together, and as one argument with any rear stop.
   HeadPart : for any rear stop, the crossing (lin3ya4_gen.SiteG) and the child's head (childHeadX). part_any : row two ordinary, any root
   lin3ya4_rt1.RootAny. part_late : row two ordinary, the root that walks it once more. part_leanA, part_lean_late : row two leaning. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo.
Local Notation rU := lin3xu0_row.rU.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Pass := lin3xu8_entry.Pass.
Local Notation upperP := lin3e223_place.upperP.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation none := lin3ya4_prop.none.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt
 lin3e671_law.rootDate.
Section Three.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation X := (4^Z.of_nat P)%Z.
Local Notation A := (12*Z.of_nat P+16+4*lin3x05_guard.contact k)%Z.
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis K4 : k mod 4=0.
Lemma k7t : 7<=k. Proof. clear -Kz. lia. Qed.
Definition HeadPart : Prop := forall hh cb,lin3ya4_rear0.RearStop n hh cb -> exists TD mg fr3,(22<=mg<=23)%Z /\ lin3ya4_gen.SiteG n TD /\ lin3w37_chain.childHeadX none none n TD hh (6*P+18) cb mg fr3.
(* Row two ordinary *)
Theorem head_anyB u lo B f TD hh cb mg fr3 : lin3ya4_rt1.RootAny n0 u B f lo -> 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u (mk2 C) hh cb -> C+4<=lastTurn k ->
 lin3xt3_two.TwoRead n f mg fr3 -> lin3w37_chain.childHeadX none none n (lin3ya4_rt1.overTail k u B (lin3e786_switch.secondOut k C) TD) hh (6*P+18) cb mg fr3.
Proof.
 intros Ra C0 Pass Cq3 (R3 & Two). destruct Ra as (Ul & _ & _ & Bot). apply lin3zg_head.head_none. assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 refine (lin3zg_head.head_two n0 z Kz u (mk2 C) lo lo (4*P+13) 0 (lin3xt3_two.twoGrow k) 0 _ (lin3e786_switch.secondOut k C) f mg fr3 TD hh cb Ul C0 Pass Cq3 (fun U=>Bot (lin3e786_switch.secondOut k C U)) R3 _ ltac:(clear;lia) ltac:(unfold lin3xt3_two.twoGrow;cbv zeta;clear -E2;lia)).
 intros U y e Y Yh H. rewrite Nat.add_0_r. exact (Two U y e ltac:(clear -Y Yh E2;lia) H).
Qed.
Theorem part_any u B f lo : lin3ya4_rt1.RootAny n0 u B f lo -> Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros Ra G Nc Far hh cb (Sz & TD & Law & Stop). pose proof k7t as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). pose proof (lin3xw1_two.two_ok k K G Nc Far) as Ok.
 do 3 eexists. split;[exact Mg|]. split;[|exact (head_anyB u lo B f TD hh cb mg fr3 Ra (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq (Two f))].
 intros U c Bt. destruct (lin3e786_fields.to_root n U c (PeanoNat.Nat.lt_le_incl _ _ K) (proj1 (lin3e786_test.second_decides k (PeanoNat.Nat.lt_le_incl _ _ K)) Ok) Bt) as (root & R1 & At).
 destruct Ra as (_ & _ & RL & _). destruct (RL _ root (lin3ya6_parts.root_bare n0 _ root At)) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End].
Qed.
Theorem part_late : C mod 4=3 -> (15*A<=352*X)%Z -> Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros M H G Nc Far hh cb (Sz & TD & Law & Stop). pose proof k7t as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & C20 & Cq & _).
 destruct (lin3ya4_rt3.edge8 n0 z Kz M H) as (Cap & Y0 & Y3 & _ & Ro). pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (lin3ya4_cover4.late_kinds n0 z Kz Z1 K4 G Nc Far ltac:(clear -C20;lia) M ltac:(clear -H X0;lia)) as (mg & fr3 & Mg & Two). pose proof (lin3xw1_two.two_ok k K G Nc Far) as Ok.
 do 3 eexists. split;[exact Mg|]. split;[exact (lin3ya4_occ0.site_any (lin3ya4_occ0.edgeB k) _ (S C) n0 TD K Ok Ro Law)|].
 refine (lin3ya4_occ0.head_edge _ n0 z TD hh cb mg fr3 Kz (proj1 Sz) (Stop _ _ _) (lin3ya4_occ0.gap_read k K M Y0 Y3 H) C12 Cq Two).
 exact (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k (PeanoNat.Nat.lt_le_incl _ _ K)) (lin3xv7_cover.odd_three _ M) Cap).
Qed.
(* row two leaning, any root lin3ya4_seed0.RootAt *)
Theorem part_leanA u mr lo B f : lin3ya4_seed0.RootAt n0 u mr B f lo -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros (Ul & Sw & RL & Bot) Lf Far hh cb (Sz & TD & Law & Stop). pose proof k7t as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (lin3xu0_row.rD k 0)=Pnx P) by reflexivity. pose proof (lin3zg_head.final_low n0 z Kz) as (_ & F976). destruct (lin3zg_head.room_grow n0 Far) as (Gr & Gr2).
 assert (Last:0<lin3e659_bound.wideMarker (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (rM k 0-1)) by (clear -Lf;unfold lin3xv4_state.LeanF in Lf;cbv zeta in Lf;tauto).
 exists (lin3zg_head.overT k u mr B (lin3xv4_state.erowB k 0 false lin3xv4_state.Lean) TD),22%Z. eexists. split;[clear;lia|]. split.
 - exact (lin3zg_head.cross_two n _ (fun U=>lin3ya4_rear0.rearOf k u mr (B (lin3xv4_state.erowB k 0 false lin3xv4_state.Lean U))) TD (fun U c=>lin3xv4_two.lean_two n0 U c (PeanoNat.Nat.lt_le_incl _ _ K) Lf) (fun U root=>RL _ root) Law).
 - apply lin3zg_head.head_none. refine (lin3zg_head.head_two n0 z Kz u mr lo lo (4*P+13) 0 (lin3f27_link.rowGrow (lin3xu0_row.rD k 0) (lin3xu0_row.rR k 0) (rU k 0) (rM k 0)) 0 _ _ f 22 _ TD hh cb Ul (proj1 Sz) (Stop _ _ Sw) Cq (fun U=>Bot (lin3xv4_state.erowB k 0 false lin3xv4_state.Lean U)) ltac:(unfold lin3f10_guard.rOK;lia) _ ltac:(clear;lia) ltac:(clear -Gr E2;lia)).
   intros U y e Y Yh H. destruct (lin3zg_head.room_first n0 z Kz y Far ltac:(clear -Yh;lia)) as (Rm & T4).
   destruct (lin3ya4_lean0.lean_read _ _ _ _ _ (lin3xv4_state.lean_date k 0 (PeanoNat.Nat.lt_le_incl _ _ K) ltac:(clear -K;lia) (rM k 0) Lf (le_n _) Last) 21 f y e ltac:(unfold lin3f10_guard.rOK;clear;lia) ltac:(unfold lin3f10_guard.rOK;clear;lia) ltac:(clear -Y E2 F976;lia)
     ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -Y T4;lia) ltac:(rewrite Dp;clear -Rm Gr2;lia) H) as (o & l & e' & y' & Run & M & W & D). rewrite Dp in M.
   exists o,l,e',y'. split;[exact Run|]. split;[exact M|]. split;[rewrite Nat.add_0_r;exact W|exact (D U)].
Qed.
Theorem part_lean_late : C mod 4=3 -> (15*A<=352*X)%Z -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros M H Lf Far hh cb (Sz & TD & Law & Stop).
 do 3 eexists. split;[|split;[exact (lin3ya4_again1.cross_lean n0 z Kz Z1 M H TD Law Lf)|exact (lin3ya4_again1.head_lean n0 z Kz Z1 M H TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M H)) Lf Far)]]. lia.
Qed.

End Three.
End lin3ya4_three3.

Module lin3ya4_cover8.
(* The child's stop, root and row two.
   rear_all : every child level has a rear stop (lin3ya4_rear0.RearStop), by lin3ya5_stops.rear_stop. root_kinds8 : every root is lin3ya4_rt1.RootAny, or
   the root that walks row two once more (C = 3 mod 4, 15 A <= 352 X), or lowRoot8 (First without its seed gap; full; or even with contact <= AP).
   head_eight : root and row two as one argument (lin3ya4_three3.HeadPart), row two ordinary or leaning; or lowRoot8, which lin3ya4_cover11.low_root
   treats. *)
Import lin3r_rules lin3e221_loop lin3xu0_state lin3xv4_state lin3xv6_kind lin3xv6_link lin3xv6_cover lin3ya6_lcover lin3xw1_cover lin3ya4_cover4
 lin3ya4_cover6 lin3yb5_cover.
Local Notation rU := lin3xu0_row.rU.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation upperP := lin3e223_place.upperP.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation X k := (4^Z.of_nat (upperP k))%Z.
Local Notation A k := (12*Z.of_nat (upperP k)+16+4*contact k)%Z.
Local Notation rootFirst k := (lin3e695_law.rootFirst k (rootDate k)).
Local Opaque lin3e671_law.rootDate lin3e9_unit.AP lin3e227_upper.tollL.
Definition lowRoot8 (k:nat) : Prop := (rootFirst k /\ ~lin3f18_sweep.seedGap k) \/ (~rootFirst k /\ ((tollL (upperP k)<=contact k)%Z \/ (rootDate k mod 2=0 /\ (contact k<=AP (upperP k))%Z))).
(* unpaid at a date 2 mod 4 *)

Section Kid.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 1<=z.
Let Z1 : 1<=z := Z2.
Hypothesis K4 : k mod 4=0.
(* The stop: every child level has one. *)
Theorem rear_all : RearS n0. Proof. exact (lin3ya5_stops.rear_stop n z Kz K4 (lin3ya1_gaps.scale64 k (PeanoNat.Nat.lt_le_incl _ _ (k7d n0 z Kz)))). Qed.
(* The root *)
Definition LateRoot : Prop := C mod 4=3 /\ (15*A k<=352*X k)%Z.
Theorem root_kinds8 : lin3ya4_cover7.AnyRoot n0 \/ LateRoot \/ lowRoot8 k.
Proof. destruct (lin3ya4_cover7.root_kinds n0 z Kz Z2 K4) as [R|R];[tauto|]. right. unfold LateRoot,lowRoot8. unfold lin3ya4_cover7.lowRoot in R. tauto. Qed.
(* The rows *)

Lemma far_two : rU k 0+5<=rM k 0.
Proof. exact (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)). Qed.
Lemma lean_fact : GoodE k 0 -> leans k 0 -> LeanF k 0.
Proof. intros G0 L. pose proof (proj1 (proj2 (proj2 G0))) as F0. rewrite (kindE_lean k 0 L) in F0. exact F0. Qed.
(* Root and row two, row two ordinary or leaning *)
Theorem head_eight : GoodE k 0 -> leans k 0 \/ (~leans k 0 /\ kindOf k 0<>Carry) -> lin3ya4_three3.HeadPart n0 \/ lowRoot8 k.
Proof.
 intros G0 Tw. pose proof far_two as Far. destruct root_kinds8 as [R|[(M & H)|T]];[| |right;exact T];left;destruct Tw as [L|(L & Nc)].
 - destruct R as (u & B & f & lo & Ra). exact (lin3ya4_three3.part_leanA n0 z Kz Z1 K4 u _ lo B f (lin3ya4_seed0.at_any n0 u B f lo Ra) (lean_fact G0 L) Far).
 - destruct R as (u & B & f & lo & Ra). exact (lin3ya4_three3.part_any n0 z Kz Z1 K4 u B f lo Ra (proj1 (proj2 G0) L) Nc Far).
 - exact (lin3ya4_three3.part_lean_late n0 z Kz Z1 K4 M H (lean_fact G0 L) Far).
 - exact (lin3ya4_three3.part_late n0 z Kz Z1 K4 M H (proj1 (proj2 G0) L) Nc Far).
Qed.

End Kid.
End lin3ya4_cover8.

Module lin3ya4_wide1.
(* Row two unpaid at a date 0 mod 4, every price with 15 A <= 352 tops (lin3xy4_gate.wideRow): the child's head, for every stop.
      head_carryB : under any root lin3ya4_seed0.RootAt;   read_late : row two read once more, for the root C = 3 mod 4, 15 A <= 352 X. *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind
 lin3xv6_link lin3e35_kap lin3e27_geo.
Local Notation rD := lin3xu0_row.rD.
Local Notation rU := lin3xu0_row.rU.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation Pass := lin3xu8_entry.Pass.
Local Notation upperP := lin3e223_place.upperP.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation none := lin3ya4_prop.none.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt
 lin3e671_law.rootDate.
Section Carry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma K7 : 7<=k. Proof. clear -Kz. lia. Qed.
Section Any.
Variables (u mr lo:nat) (B:list run->list run) (f:lin3f27_link.front).
Hypothesis Ra : lin3ya4_seed0.RootAt n0 u mr B f lo.
Theorem head_carryB TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u mr hh cb -> C+4<=lastTurn k ->
 lin3xy4_gate.wideRow k 0 -> rU k 0+5<=rM k 0 -> lin3ya4_car0.HeadS none none (lin3ya4_car2.slack k) n (lin3zg_head.overT k u mr B (rowsRuns [rowV k 0 false Carry]) TD) hh (6*P+18) cb 22 lin3f27_link.FE.
Proof.
 intros C0 Pass Cq3 Wd Far. destruct Ra as (Ul & _ & _ & Bot). pose proof K7 as K. pose proof (lin3zg_head.final_low n0 z Kz) as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 refine (lin3zg_head.head_two n0 z Kz u mr lo lo (4*P+13) 0 ((rM k 0-S (rU k 0))*(Pnx P+3)+x/2+2) _ _ (rowsRuns [rowV k 0 false Carry]) f 22 _ TD hh cb Ul C0 Pass Cq3 (fun U=>Bot (rowsRuns [rowV k 0 false Carry] U)) ltac:(unfold lin3f10_guard.rOK;lia) _ ltac:(clear;lia) _).
 - intros U y e Y Yh H. destruct (lin3zg_head.room_first n0 z Kz y Far ltac:(clear -Yh;lia)) as (Rm & T4).
   destruct (lin3ya4_wide0.read_wide k 0 K ltac:(lia) Wd 21 f y e ltac:(unfold lin3f10_guard.rOK;lia) ltac:(clear -Y E2 F976;lia) ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T4 Y;lia) ltac:(rewrite Dp;clear -Rm;lia) H)
    as (o & l & e' & y' & Run & M & W & D). rewrite Dp in M,W. exists o,l,e',y'. split;[exact Run|]. split;[exact M|]. split;[rewrite Nat.add_0_r;change (rU k 0) with x in *;clear -W;lia|exact (D U)].
 - assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
   change (rU k 0) with x in *. change (rM k 0) with (S (finalK k)) in *. rewrite Sl.
   assert (R1:rM k 1<=finalK k/2). { change (rM k 1) with (thirdLength x). unfold lin3e565_tail.thirdLength. pose proof (Nat.Div0.mul_div_le (x-9) 4). apply Nat.div_le_lower_bound;lia. }
   replace (S (finalK k)-S x) with (finalK k-x) by (clear;lia). cbn [Nat.mul]. clear -R1 E2. lia.
Qed.
End Any.
Section Late.
Hypothesis M3 : C mod 4=3.
Hypothesis Hl : (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z.
Local Notation FE := lin3f27_link.FE.
Theorem read_late : lin3xy4_gate.wideRow k 0 -> rU k 0+5<=rM k 0 -> lin3ya4_again1.ReadTwo n0 (rowsRuns [rowV k 0 true Carry]) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+2) FE.
Proof.
 intros Wd Far U y e Y Yhi Fr. pose proof K7 as K. pose proof (lin3ya4_again1.room_two n0 z Kz Z1 M3 y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct (lin3zg_head.final_low n0 z Kz) as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 destruct (lin3ya4_wide0.read_raised k 0 K ltac:(lia) Wd 21 y e (lin3ya4_again1.raised_here n0 z Kz Z1 M3 Hl) ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;lia) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
End Late.
End Carry.
End lin3ya4_wide1.
