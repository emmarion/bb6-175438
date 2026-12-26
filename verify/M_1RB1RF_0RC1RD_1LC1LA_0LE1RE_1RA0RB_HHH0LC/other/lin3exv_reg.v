From L3 Require lin3exv_law lin3exv_rows lin3exv_edge lin3exv_dates.
From L3 Require lin3xm8_reg lin3xp7_reg lin3xo5_root lin3x05_shape lin3w23_marker lin3xq3_reg lin3exv_num lin3exv_two2 lin3exv_step lin3exv_face.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ex4_kid lin3xq3_edge lin3xq3_chain lin3xq3_bottom lin3xq3_rows lin3xi2_num lin3xi2_spent lin3xi2_face lin3xi2_reg lin3xh0_reg lin3xo1_reg lin3xm8_reg lin3z07_cap lin3v23_size lin3x04_size lin3v22_cap lin3f49_tail lin3f34_rows lin3i30_top lin3f34_entry lin3xp0_reg lin3w48_c_w11_tests lin3i49_final lin3e572_depth lin3e572_real lin3e565_tail lin3e774_inside.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w11_rows lin3w14_head lin3w14_stop lin3w23_marker lin3w24_tight lin3w32_cstop lin3w32_cthree lin3w36_dec lin3w37_chain lin3w37_stop lin3w41_head lin3w41_stop lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w24_two lin3w48_c_w36_level lin3w48_c_w36_test lin3w48_c_w37_level lin3w48_c_w39_tight lin3w48_c_w41_level lin3w48_c_w44_tight lin3w48_fast lin3w56_head lin3x04_dec lin3x04_exits lin3x04_heads lin3x04_site lin3x04_step lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3x32_frame lin3x52_root lin3y03_gap lin3y03_kid lin3y03_level lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
From L3 Require Import lin3e41_tow lin3xh0_reg.
From BusyCoq Require BB62 TM.
From L3 Require lin3xi2_step lin3xi2_pass lin3xi2_gap lin3xi2_num lin3xi2_face lin3xi2_spent lin3xg0_reg lin3xg0_rest lin3ex4_wide lin3xd7_reg lin3e786_test lin3e786_switch lin3ex4_pass lin3ex4_root lin3ex4_reg lin3ex4_wide lin3xd7_reg lin3xd7_root lin3y04_switch lin3w58_rest lin3xg0_rest lin3xg0_pass lin3w54_wfast lin3w54_wlevel lin3e668_law lin3e671_law lin3e699_guard lin3e699_pin lin3i22_rear lin3v05_end.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
From L3 Require Import lin3xg0_reg.
From BusyCoq Require BB62 TM.
From L3 Require lin3xp7_gone lin3xp7_face lin3xh1_reg lin3ex4_pass lin3w48_c_w12_level lin3xo1_reg lin3xm8_reg lin3i22_rear lin3v05_end lin3x32_frame lin3e671_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e83_law lin3w48_fast lin3y03_num lin3y03_level lin3xh0_reg.
Local Open Scope nat_scope.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
From L3 Require Import lin3xi2_reg.
(* lin3exv_reg (work/lin3exv/gen.py): THE CHECKERS WITHOUT THE TESTS ON THE NEXT ROW'S MARKER 0.  n0 = level - 5, z = level - 7.
   occThreeT : occupied root (Low, Mid or High) at C = 3 mod 4, row two Paid, pinch or fold, every stop of stopR: no goneTwoT, no cutT at F+2.  Contains lin3xp7_reg.highGoneT.
   zeroLevelS: row two unpaid at 0 mod 4: no threeOK, and zeroRowS for zeroRowT.  Contains lin3xi2_reg.zeroLevelT.
   kidS      : the child form of 276 with under2T (row two's price under 2 X) for zeroT k 1 (row three's marker 0). *)
Definition isOcc (r:RegLevel) : bool := match gR r,gW r with (Low|Mid|High),Paid => true | _,_ => false end.
Definition occThreeT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 isOcc r &&& lin3ex4_pass.stopR k (gS r) &&& (gC r mod 4=?3)%Z &&& commonT n0 z r.
Theorem occ_three_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> occThreeT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold occThreeT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & D). apply both in H. destruct H as (B & R).
 destruct (reg_parts n0 z r T) as ((Kz & Z1 & Zb0) & (V & _ & _ & _) & P & SP & RP & EX & EF & Rw & Fl).
 destruct (lin3ex4_pass.stop_pass n0 z (gS r) Kz Z1 P R SP) as (M & fr & qe & h & LP & Sz).
 unfold isOcc in B. unfold rowsP in Rw. pose proof (mod_date _ r 3 V D) as M3.
 assert (K:7<=level (S n0)) by (clear - Kz;lia).
 assert (W:gW r=Paid) by (destruct (gR r);try discriminate B;destruct (gW r);try discriminate B;reflexivity). rewrite W in Rw.
 destruct (lin3w48_c_w12_level.row2 _ z _ _ _ _ _ _ K Kz EX EF Rw) as (_ & Tl & _).
 pose proof (lin3w23_marker.last_marker _ K P) as Lq.
 assert (Rt:lin3x05_cross.occRoot (level (S n0))).
 { destruct (gR r);try discriminate B;cbn [rootP] in RP.
   - exact (lin3x05_shape.occ_root_low (S n0) z Kz M3 RP Tl Lq).
   - exact (lin3x05_shape.occ_root_middle (S n0) z Kz M3 RP Tl Lq).
   - exact (lin3xo5_root.occ_root_high (S n0) z Kz M3 RP Tl Lq). }
 exact (lin3exv_face.occ_three_all n0 z src _ _ _ _ _ _ M fr qe h Kz Z1 (cap_ok z Zb0) EX EF Fl LP Sz Start Nx M3 Rt Rw).
Qed.
Lemma occ_three_route n0 z r : occThreeT n0 z r=true -> level (S n0) mod 4<>0.
Proof.
 intros H E. unfold occThreeT in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H).
 unfold lin3ex4_pass.stopR in H. rewrite E in H. discriminate H.
Qed.
Theorem keep_high n0 z r : lin3xp7_reg.highGoneT n0 z r=true -> occThreeT n0 z r=true.
Proof.
 intro H. unfold lin3xp7_reg.highGoneT in H. cbv zeta in H. apply both in H. destruct H as (H & T). apply both in H. destruct H as (H & _). apply both in H. destruct H as (H & D). apply both in H. destruct H as (B & R).
 unfold occThreeT. cbv zeta. rewrite R,D,T. unfold lin3xh1_reg.isHigh in B. unfold isOcc. destruct (gR r);try discriminate B. destruct (gW r);try discriminate B. reflexivity.
Qed.
Definition rowS (k z:nat) (r:RegLevel) : bool :=
 let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 (match gW r with Low2 => true | _ => false end) &&& frontT U4 us z &&& lin3exv_num.zeroRowS k U2 (F+1)%Z X &&& restF k z X U2 U3 U4 us.
Definition zeroLevelS (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 rootZ r &&& sizeT k z r &&& stopZ n0 z r &&& rootT k (gR r) (gC r) &&& rowS k z r.
Theorem zero_levelS n0 z r (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> zeroLevelS n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold zeroLevelS in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St). apply both in H. destruct H as (B & Sz).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (root_ok k (gR r) (gC r) K Ro) as (V & P & RP).
 destruct (stop_from_zero n0 z r Sz A5 P St) as (VQ & M & fr & qe & h & LP & Sp). fold k in VQ.
 assert (Cq:rootDate k<=lin3e699_guard.lastTurn k) by (clear - V VQ A2;lia).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A3;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF. pose proof (cap_ok z A4) as Zb.
 unfold rowS in Rw. cbv zeta in Rw. do 3 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in R1. rewrite rest_eq in R.
 destruct (lin3exv_num.zero_facts_short k _ _ (row 0 r) K EX EF R0) as (E2 & Zt & _ & Ch).
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 unfold rootZ in B. destruct (gR r);try discriminate B;cbn [rootP] in RP;cbv zeta in RP;
  exact (lin3exv_step.zero_firstS n0 z src _ _ _ _ _ M fr qe h Sz A5 Zb P Big EX R1 LP Sp E2 Zt Tp R RP Cq Start Nx).
Qed.
Theorem keep_zero n0 z r : zeroLevelT n0 z r=true -> zeroLevelS n0 z r=true.
Proof.
 intro H. unfold zeroLevelT in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). unfold zeroLevelS. cbv zeta. rewrite H.
 unfold rowZ in Rw. cbv zeta in Rw. do 5 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). unfold rowS. cbv zeta. rewrite Rw,R2,R,(lin3exv_num.zero_row_weaker _ _ _ _ R1). reflexivity.
Qed.
Theorem third_upS k z X U2 U3 U4 us : 7<=k -> k=z+7 -> pK k=X -> Z.of_nat (horizonX k)=U2 -> lin3w48_c_w17_rest.restT k z X U2 U3 U4 us=true ->
 0<lin3e659_bound.wideMarker (lin3e41_fin.d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (lin3e565_tail.thirdLength (lin3e653_start.horizonX k)) -> lin3xq3_rows.thirdUp k.
Proof.
 intros K Kz EX E2 T Zu.
 assert (Lo2:(9<=U2)%Z) by (eapply lin3w48_c_w17_rest.parts;eassumption).
 pose proof (lin3w48_c_w17_rest.third_facts k z X U2 U3 U4 us) as TF.
 repeat match type of TF with ?A -> _ => specialize (TF ltac:(assumption)) end. destruct TF as (V3 & J & N9 & Big & Pd & Ma & _).
 pose proof (lin3w48_c_w12_level.length_at _ _ E2 ltac:(clear -E2 Lo2;lia)) as EL.
 unfold lin3xq3_rows.thirdUp. cbv zeta. split;[clear -Big;lia|]. split;[exact J|]. split;[clear -Big;lia|]. split;[exact Pd|]. split;[exact Ma|].
 exact Zu.
Qed.
Definition kidS (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=callZ r in let U2:=row 0 r in let U3:=row 1 r in let U4:=row 2 r in let us:=above z r in
 Nat.eqb (k mod 4) 0 &&& (match gS r with Wide => true | _ => false end) &&& lin3xi2_reg.rootZ r &&& (match gW r with Low2 => true | _ => false end) &&& (gC r mod 4=?3)%Z &&& (U2+4<=?F)%Z
 &&& sizeT k z r &&& stopT k Wide (gQ r) &&& rootT k (gR r) (gC r) &&& gapT k (gC r)
 &&& frontT U4 us z &&& lin3exv_num.zeroRowS k U2 (F+1)%Z X &&& lin3exv_two2.under2T k 0 U2 (U2/2)%Z X &&& restF k z X U2 U3 U4 us &&& childT k U4 us z.
Theorem kid_zeroS n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> kidS n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H. unfold kidS in H. cbv zeta in H. set (n:=S n0) in *. set (k:=level n) in *.
 do 14 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.eqb_eq in R9. apply Z.leb_le in R8.
 rename R7 into Sz. unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (root_ok k (gR r) (gC r) K R5) as (V & P & RP). destruct (stop_ok k Wide (gQ r) K R6) as (VQ & SP). cbn [stopP] in SP. cbv zeta in SP.
 assert (First:rootFirst k (rootDate k)) by (unfold lin3xi2_reg.rootZ in R11;unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate R11;exact RP).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (gC r) ltac:(clear - A3;lia) V) as EF.
 apply front_ok in R3. rewrite rest_eq in R0.
 destruct (lin3exv_num.zero_facts_short k _ _ (row 0 r) K EX EF R2) as (E2 & Zt & _ & Ch).
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 pose proof (third_upS k z _ _ _ _ _ K Sz EX E2 R0 (lin3exv_two2.saved_by_price k _ _ K EX E2 (proj1 Zt) ltac:(pose proof (proj1 (proj2 (proj2 Zt))) as Bg;clear - Bg;lia) R1)) as Tu.
 pose proof (lin3y03_gap.gap_ok k (gC r) K P V R4) as Sg.
 destruct (lin3w48_c_w37_level.wide_sides n z Sz P SP) as (Rm & U4 & Ln).
 pose proof (lin3ex4_kid.size_ok k Wide K) as Ho. cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in Ho. destruct Ho as (C0 & Hh).
 assert (M3:rootDate k mod 4=3).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact R9. }
 refine (lin3xq3_reg.zero_kid_step n0 z src (lin3xq3_bottom.wideTailB n) _ _ _ _ _ _ _ Sz H A5 _ C0 Hh EX E2 Zt Tp R0 R R3 _ Tu First _ M3 _
   (lin3xq3_bottom.wide_child_siteB n z Sz H SP Rm Ln First Sg) (lin3xq3_bottom.wide_child_stopB n z Sz H SP Rm U4 Ln First Sg) Start Nx).
 - clear - A4. lia.
 - fold n k. clear - R8 E2 EF. unfold callZ in R8. lia.
 - fold n k. clear - V A3. lia.
 - fold n k. clear - V VQ A2. lia.
Qed.
Theorem keep_kid n0 z r : lin3xq3_reg.kidZ n0 z r=true -> lin3exv_two2.under2T (level (S n0)) 0 (row 0 r) (row 0 r/2)%Z (scaleT (level (S n0)))=true -> kidS n0 z r=true.
Proof.
 intros H U. unfold lin3xq3_reg.kidZ in H. cbv zeta in H. do 14 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 unfold kidS. cbv zeta. rewrite H. match goal with A:lin3xi2_num.zeroRowT _ _ _ _=true |- _ => apply lin3exv_num.zero_row_weaker in A end.
 repeat match goal with A:?b=true |- _ => first [rewrite A;clear A|clear A] end. reflexivity.
Qed.
Lemma kidS_route n0 z r : kidS n0 z r=true -> level (S n0) mod 4=0.
Proof. intro H. unfold kidS in H. cbv zeta in H. do 14 (apply both in H;destruct H as (H & _)). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Lemma zeroS_route n0 z r : zeroLevelS n0 z r=true -> level (S n0) mod 4<>0.
Proof.
 intros H E. unfold zeroLevelS in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H).
 unfold stopZ in H. cbv zeta in H. match type of H with (if ?b then _ else _)=true => destruct b eqn:G end.
 - do 2 (apply both in G;destruct G as (G & _)). unfold modT in G. apply Nat.eqb_eq in G. rewrite E in G. discriminate G.
 - apply both in H. destruct H as (H & _). unfold lin3xi2_pass.stopRB in H. rewrite E in H. discriminate H.
Qed.
(* over any sound checker of the merged table type *)
Definition fourOver (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if occThreeT n0 z r then true else if zeroLevelS n0 z r then true else if kidS n0 z r then true else old n0 z t | _ => old n0 z t end.
Theorem four_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (fourOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold fourOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (occThreeT n0 z r) eqn:E;[exact (occ_three_level n0 z r src Start Nx E)|]. destruct (zeroLevelS n0 z r) eqn:E1;[exact (zero_levelS n0 z r src Start Nx E1)|].
 destruct (kidS n0 z r) eqn:E2;[exfalso;exact (M (kidS_route n0 z r E2))|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem four_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (fourOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold fourOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (occThreeT n0 z r) eqn:E;[destruct (occ_three_route n0 z r E M)|]. destruct (zeroLevelS n0 z r) eqn:E1;[destruct (zeroS_route n0 z r E1 M)|].
 destruct (kidS n0 z r) eqn:E2;[exact (kid_zeroS n0 z r src Start Nx E2)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem four_over_keep old n0 z t : old n0 z t=true -> fourOver old n0 z t=true.
Proof. intro H. unfold fourOver. destruct t as [r|r|r];try exact H. destruct (occThreeT n0 z r);[reflexivity|]. destruct (zeroLevelS n0 z r);[reflexivity|]. destruct (kidS n0 z r);[reflexivity|exact H]. Qed.
