From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e223_place lin3e257_measured lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e695_law lin3e696_last lin3e696_law lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e83_law lin3e9_unit lin3ex4_head lin3ex4_kid lin3ex4_ohead lin3ex4_ostop lin3ex4_wide lin3f01_site lin3f03_guard lin3f18_sweep lin3f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w23_marker lin3w37_chain lin3w37_stop lin3w41_band lin3w41_head lin3w43_face lin3w48_c_w12_level lin3w48_c_w14_facts lin3w48_c_w37_level lin3w48_c_w41_level lin3w48_fast lin3w56_head lin3x04_dec lin3x04_heads lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_site lin3x32_frame lin3x52_root lin3x92_level lin3xe9_child lin3xe9_kid lin3xh1_contact lin3xh1_root lin3xj5_kid lin3xk0_kid lin3xs4_kstep lin3xs4_ostop lin3xs4_two lin3y03_kid lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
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
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
From L3 Require Import lin3ex4_kid.
Local Notation childHeadX := lin3w37_chain.childHeadX.
Local Notation childRowsW := lin3w37_chain.childRowsW.
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z.
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
From L3 Require lin3exv_dates lin3xs4_kid lin3xt3_two lin3xt3_head lin3xe6_odd lin3w48_c_w18_two lin3w48_c_w17_two lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w11_tests lin3w11_rows lin3w17_low lin3xj5_kid lin3xh1_root lin3xh1_contact.
(* lin3xt3_kid (work/lin3xt3): THE CHILD LEVEL WITH ROW TWO UNPAID AT DATE 1, 2 OR 3 mod 4, behind any stop and any of nine root classes, level a variable.
   low3_facts : date 2 mod 4 from the limit, X/4 (floor (2^18+1)/2^20 of lin3xt7_rows; it was 2 X);  two_part : row two read behind any front, and the rows from three up;  kid_two_step : the child level.  Nothing here says that the machine never halts. *)
Local Notation restT := lin3w48_c_w17_rest.restT.
Local Notation TwoRead := lin3xt3_two.TwoRead.
Local Notation RootFrom := lin3xt3_head.RootFrom.
Local Notation arriveE := lin3xt3_head.arriveE.
Local Notation seedU := lin3xt3_head.seedU.
From L3 Require lin3xt7_rows lin3xt3_floor lin3xt3_floorodd.
Local Notation seedB := lin3xt3_head.seedB.
Local Notation KidStop := lin3xs4_kid.KidStop.
Local Notation KidStopO := lin3xs4_kid.KidStopO.
Local Notation KidHead := lin3xs4_kid.KidHead.
Local Notation KidHeadO := lin3xs4_kid.KidHeadO.
Local Notation KidRows := lin3xs4_kid.KidRows.
Local Notation none := (fun _:nat=>0).
Definition low3T k (X F U2:Z) : bool :=
 (lin3w48_c_w11_tests.safeT k 0 (U2-1) X && lin3xt7_rows.over20T k 0 U2 (U2/2) X && lin3w48_c_w17_two.underT k 0 U2 (U2/2) X
  && (U2 mod 4=?2) && (U2+4<=?F) && (2*(8*Z.of_nat k+64)<=?U2))%Z%bool.
Local Opaque lin3w48_c_w11_tests.safeT lin3w48_c_w11_tests.highT lin3w48_c_w11_tests.zeroT lin3xt7_rows.over20T lin3w48_c_w17_two.underT.
Theorem low3_facts k X F U2 : 7<=k -> pK k=X -> Z.of_nat (finalK k)=F -> low3T k X F U2=true ->
 Z.of_nat (horizonX k)=U2 /\ lin3e786_switch.secondToll k=false /\ lin3e786_test.secondOK k=true /\ lin3x04_dec.lowDec k.
Proof.
 intros K EX EF T. unfold low3T in T. repeat rewrite Bool.andb_true_iff in T.
 destruct T as (((((T1 & T2) & T3) & T7) & T8) & T9).
 apply Z.eqb_eq in T7. apply Z.leb_le in T8. apply Z.leb_le in T9.
 assert (Eh:exists h,Z.of_nat (S h)=U2) by (exists (Z.to_nat (U2-1));lia). destruct Eh as (h & EU).
 pose proof (lin3w11_rows.half_le (S h)) as Hf.
 assert (E2:Z.of_nat (S h/2)=(U2/2)%Z) by (rewrite Nat2Z.inj_div,EU;reflexivity).
 assert (M4:S h mod 4=2) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,EU;exact T7).
 destruct (lin3xt3_floor.second_low20 k h K (lin3w48_c_w11_tests.safe_test k 0 h (U2-1)%Z X K EX ltac:(lia) T1)
   (lin3xt7_rows.over20_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T2) (lin3w48_c_w17_two.under_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T3))
   as (Hx & Toll & _ & Wx & Ok). specialize (Ok (or_intror M4)).
 pose proof (lin3w11_rows.row_second k K) as R.
 pose proof (lin3xt7_rows.row_over20 k 0 _ _ (S h) (S h/2) K R Hf (lin3xt7_rows.over20_test k 0 (S h) (S h/2) _ _ X K EX EU E2 Hf T2)) as Q4.
 destruct (lin3exv_dates.after_paid k 0 _ _ (S h) K R ltac:(clear -M4;pose proof (Nat.div_mod (S h) 4 ltac:(lia));pose proof (Nat.div_mod (S h) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S h) 2 ltac:(lia));lia) ltac:(clear -EU T9 K;lia) Q4) as (Pd & Bk).
 assert (C20:20<=rootDate k) by (clear -EF T8 T9 K;pose proof (Nat.div_mod_eq (rootDate k-12) 4);unfold lin3e668_law.finalCall in *;lia).
 split;[rewrite Hx;exact EU|]. split;[exact Toll|]. split;[exact Ok|].
 apply (lin3w17_low.low_dec k K);rewrite ?Hx.
 - exact M4.
 - exact Toll.
 - clear -EU EF T8. lia.
 - clear -EU T9. lia.
 - exact Wx.
 - exact Pd.
 - exact Bk.
 - exact (lin3exv_dates.ordinary_final k _ _ K R C20).
Qed.
Definition low3F k (X F U2:Z) : bool := let e:=direct k X 0 in
 if (U2 mod 4=?2)%Z then if (U2+4<=?F)%Z then if (2*(8*Z.of_nat k+64)<=?U2)%Z then if safeE e (U2-1) X then if lin3xt3_floorodd.over20E e U2 (U2/2) X then underE e U2 (U2/2) X else false else false else false else false else false.
Lemma low3_eq k X F U2 : low3F k X F U2=low3T k X F U2.
Proof.
 unfold low3F,low3T. cbv zeta. rewrite safe_e,lin3xt3_floorodd.over20_e,under_e.
 generalize (U2 mod 4=?2)%Z (U2+4<=?F)%Z (2*(8*Z.of_nat k+64)<=?U2)%Z (lin3w48_c_w11_tests.safeT k 0 (U2-1) X) (lin3xt7_rows.over20T k 0 U2 (U2/2) X) (lin3w48_c_w17_two.underT k 0 U2 (U2/2) X).
 intros [] [] [] [] [] [];reflexivity.
Qed.
(* ROW TWO UNPAID, date 1, 2 or 3 mod 4, and the rows above it *)
Definition twoT k z (X F U2 U3 U4:Z) us : bool := (if (U2 mod 4=?2)%Z then low3F k X F U2 else (U2+4<=?F)%Z &&& lin3xt3_floorodd.odd20F k X F U2) &&& restF k z X U2 U3 U4 us.
Lemma mg_range v : (22<=21+botMg v<=23)%Z. Proof. pose proof (lin3f27_fold.botMg_bound v). lia. Qed.
Theorem two_part n z X F U2 U3 U4 us : let k:=level n in k=z+7 -> (Z.of_nat z<=1000000)%Z -> pK k=X -> Z.of_nat (finalK k)=F ->
 twoT k z X F U2 U3 U4 us=true -> childT k U4 us z=true -> lin3w48_c_w12_level.fronts U4 us z=F1 ->
 lin3e786_switch.secondToll k=false /\ exists mg3 fr3,(forall fr,TwoRead n fr mg3 fr3) /\ forall la lb,KidRows n z la lb mg3 fr3.
Proof.
 intros k Kz Zc EX EF T Ct Fl. assert (K:7<=k) by (clear -Kz;lia). unfold twoT in T. apply both in T. destruct T as (L & R). rewrite rest_eq in R.
 assert (Rows:forall mg3 fr3,(22<=mg3<=23)%Z -> Z.of_nat (horizonX k)=U2 -> lin3e786_test.secondOK k=true -> forall la lb,KidRows n z la lb mg3 fr3).
 { intros mg3 fr3 B E2 S2 la lb. split;[exact (lin3w48_c_w17_rest.level_entry k z X U2 U3 U4 us K Kz EX E2 R)|]. split;[exact S2|]. intros hh cb (_ & _ & Hh).
   do 3 eexists. apply lin3w37_chain.rows_paidW.
   exact (lin3v23_rows.child_rows_dec4 la lb n z hh cb mg3 fr3 Kz B (lin3v23_low.low_floorR la lb n z hh cb Kz Hh) Zc
    (lin3w48_c_w17_step.child_dec_rest n z X U2 U3 U4 us Kz K EX E2 R Ct fr3 Fl)). }
 destruct (U2 mod 4=?2)%Z eqn:M.
 - rewrite low3_eq in L. destruct (low3_facts k X F U2 K EX EF L) as (E2 & Tl & S2 & Ld). split;[exact Tl|].
   exists (21+botMg (lin3v18_second.spentFields k))%Z,F1. split;[intro fr;exact (lin3xt3_two.two_low n z fr Kz Ld)|].
   apply Rows;[|exact E2|exact S2]. pose proof (lin3f27_fold.botMg_bound (lin3v18_second.spentFields k)) as B. clear -B. lia.
 - apply both in L. destruct L as (Dn & L). apply Z.leb_le in Dn. rewrite lin3xt3_floorodd.odd20_eq in L. destruct (lin3xt3_floorodd.odd20_facts k X F U2 K EX EF L) as (E2 & Tl & S2 & Od & Ok & J & Big & Pd & Ma & Mb).
   split;[exact Tl|].
   assert (T4:horizonX k+4<=finalK k) by (clear -E2 EF Dn;lia).
   assert (O:lin3xt3_two.oddTwo k).
   { split;[exact Tl|]. split;[exact Od|]. split;[exact Ok|]. split;[exact T4|]. split;[exact Big|]. split;[exact Pd|]. split;[exact Ma|exact Mb]. }
   do 2 eexists. split;[intro fr;exact (lin3xt3_two.two_odd n z Kz O fr)|].
   exact (Rows _ _ (mg_range _) E2 S2).
Qed.
(* THE HEAD at any stop: root pass times row two *)
Theorem kid_head n z fr mg3 fr3 : level n=z+7 -> RootFrom n (arriveE (level n)) (seedU (level n)) (seedB (level n)) fr -> TwoRead n fr mg3 fr3 -> KidHead n none none mg3 fr3.
Proof.
 intros Kz Root Two TD hh cb (C0 & _) Stop. exists (3*upperP (level n)+9). split;[exact (le_n _)|].
 exact (lin3xt3_head.head_two n z TD hh cb _ _ _ fr mg3 fr3 Kz C0 (lin3xt3_head.to_seed n TD hh cb Stop) Root Two).
Qed.
Lemma rc_big P : 3*P+9<=6*P+18. Proof. lia. Qed.
Theorem kid_head_occ n z fr mg3 fr3 : let k:=level n in k=z+7 -> rootDate k+4<=lastTurn k -> RootFrom n (arriveE k) (S (rootDate k)) (lin3x05_one.occBottom k) fr -> TwoRead n fr mg3 fr3 -> KidHeadO n none none mg3 fr3.
Proof.
 intros k Kz Cq Root Two TD hh cb (C0 & _) Stop. assert (Lt:S (rootDate k)<lastTurn k) by (clear -Cq;lia). exists (3*upperP k+9). split;[exact (rc_big (upperP k))|].
 exact (lin3xt3_head.head_two n z TD hh cb _ _ _ fr mg3 fr3 Kz C0 (lin3xt3_head.to_occ n TD hh cb Lt Stop) Root Two).
Qed.
Lemma gr1 P : P+3<=2*P+7<=4*P+12. Proof. lia. Qed.
Lemma gr2 P : P+3<=P+4<=4*P+12. Proof. lia. Qed.
Lemma gr3 P : P+3<=3*P+7<=4*P+12. Proof. lia. Qed.
Theorem free_root n z r : let k:=level n in let C:=rootDate k in k=z+7 -> 12<=C -> C+4<=lastTurn k -> rootP k (gR r) -> rootX (gC r mod 4) (gR r) Paid=true -> Z.of_nat C=gC r ->
 rootCase k C /\ exists fr,RootFrom n (arriveE k) (seedU k) (seedB k) fr.
Proof.
 intros k C Kz C12 Cq RP Rt V. assert (K:7<=k) by (clear -Kz;lia).
 assert (M4:exists a,C mod 4=a /\ (gC r mod 4=Z.of_nat a)%Z /\ a<4).
 { exists (C mod 4). split;[reflexivity|]. split;[rewrite <-V;symmetry;exact (Nat2Z.inj_mod C 4)|exact (Nat.mod_upper_bound C 4 ltac:(clear;lia))]. }
 destruct M4 as (a & M & Mz & A4). rewrite Mz in Rt. unfold rootP in RP. cbv zeta in RP. fold C in RP.
 assert (First1:rootFirst k C -> exists fr,RootFrom n (arriveE k) (seedU k) (seedB k) fr).
 { intro Fi. assert (Cq3:C+3<=lastTurn k) by (clear -Cq;lia). destruct a as [|[|[|[|a]]]];[eexists;exact (lin3xt3_head.first_01E n FE K Fi C12 Cq3 (or_introl (conj M eq_refl)))
   |eexists;exact (lin3xt3_head.first_01E n lin3f27_link.FV K Fi C12 Cq3 (or_intror (conj M eq_refl)))|eexists;exact (lin3xt3_head.first_two n K Fi C12 M)
   |eexists;exact (lin3xt3_head.first_three n K Fi C12 M Cq3)|exfalso;clear -A4;lia]. }
 destruct (gR r);cbn [rootX paidRow orb andb] in Rt;try discriminate Rt.
 - split;[left;exact RP|exact (First1 RP)].
 - split;[left;exact RP|exact (First1 RP)].
 - split;[right;left;exact (proj2 RP)|]. destruct RP as (NF & Fu). destruct a as [|[|[|[|a]]]];try discriminate Rt;[| |exfalso;clear -A4;lia].
   + eexists. exact (lin3xt3_head.seed_V n (2*upperP k+7) K Cq (gr1 _) (lin3x04_heads.child_root_extra n K NF Fu C12 M)).
   + eexists. exact (lin3xt3_head.seed_F n _ K (lin3w41_head.child_root_full3 n K NF Fu C12 M Cq)).
 - split;[right;right;exact RP|]. destruct a as [|[|[|[|a]]]];try discriminate Rt;[| |exfalso;clear -A4;lia].
   + eexists. exact (lin3xt3_head.seed_V n (upperP k+4) K Cq (gr2 _) (lin3x04_heads.child_root_empty n K RP C12 M)).
   + eexists. exact (lin3xt3_head.seed_1 n (3*upperP k+7) K Cq (gr3 _) (lin3x52_root.child_root_empty2 n K RP C12 M)).
Qed.
Definition freeR (k:nat) (r:RegLevel) : bool := rootX (gC r mod 4) (gR r) Paid &&& (if isFirst (gR r) then gapT k (gC r) else true).
Definition occR (k:nat) (r:RegLevel) : bool := (gC r mod 4=?1)%Z &&& match gR r with Low|High => true | _ => false end &&& ogapT k (gC r).
Definition kidTwoT (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& sizeT k z r &&& stopT k (gS r) (gQ r) &&& rootT k (gR r) (gC r) &&& frontT (row 2 r) (above z r) z &&&
 twoT k z (scaleT k) (callZ r) (row 0 r) (row 1 r) (row 2 r) (above z r) &&& childT k (row 2 r) (above z r) z &&& lin3xs4_kid.kidStopT k (gS r) (gQ r) &&&
 (if freeR k r then true else occR k r).
Theorem kid_two_step n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> kidTwoT n0 z r=true -> lin3xs4_kid.lineStep (S n0) z src.
Proof.
 intros Start Nx H. unfold kidTwoT in H. cbv zeta in H. set (n:=S n0) in *. set (k:=level n) in *.
 do 9 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Z.leb_le in A7.
 rename A6 into Sz. unfold sizeT in Sz. do 7 (apply both in Sz;let B:=fresh "B" in destruct Sz as (Sz & B)). clear B B0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in B5. apply Z.leb_le in B1,B2,B3,B4.
 assert (K:7<=k) by (clear - Sz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear -B4;lia).
 destruct (stop_ok k (gS r) (gQ r) K A5) as (VQ & SP). destruct (root_ok k (gR r) (gC r) K A4) as (V & Pk & RP).
 assert (Big:2*(8*k+64)<=rootDate k) by (clear -V B3;lia). assert (C12:12<=rootDate k) by (clear -Big;lia).
 assert (Cq4:rootDate k+4<=lastTurn k) by (clear - V VQ A7;lia).
 destruct (two_part n z (scaleT k) (callZ r) (row 0 r) (row 1 r) (row 2 r) (above z r) Sz Zc (scale_ok k) (final_ok k (gC r) ltac:(clear -B3;lia) V) A2 A1 (front_ok _ _ _ A3))
  as (_ & mg3 & fr3 & Two & Rows).
 destruct (freeR k r) eqn:Fr.
 - unfold freeR in Fr. apply both in Fr. destruct Fr as (Rt & Gp).
   destruct (free_root n z r Sz C12 Cq4 RP Rt V) as (RC & fr & Root).
   assert (Sg:seedGap k).
   { destruct (isFirst (gR r)) eqn:If;[exact (gap_ok k (gC r) K Pk V Gp)|]. intro Fi. exfalso.
     unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate Rt;try discriminate If;[exact (proj1 RP Fi)|exact (proj1 (lin3v15_empty.empty_not_first k _ K RP) Fi)]. }
   pose proof (lin3xs4_kid.kid_free_stop n0 z r Sz H Pk SP VQ A0 Cq4 Big RC Sg) as Stop.
   exact (lin3xs4_kid.product_kid n0 z _ _ _ _ _ _ src Sz H B5 RC Stop (kid_head n z fr mg3 fr3 Sz Root (Two fr)) (Rows _ _) Start Nx).
 - unfold occR in A. do 2 (apply both in A;let E:=fresh "E" in destruct A as (A & E)). apply Z.eqb_eq in A.
   assert (M:rootDate k mod 4=1) by (apply Nat2Z.inj;rewrite Nat2Z.inj_mod,V;exact A).
   assert (Odd:rootDate k mod 2=1).
   { clear -M. pose proof (Nat.div_mod_eq (rootDate k) 4). pose proof (Nat.div_mod_eq (rootDate k) 2). pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia)). lia. }
   pose proof (ogap_ok k (gC r) K Pk V E) as Og. unfold rootP in RP. cbv zeta in RP.
   assert (Occ:capped k /\ contact4 k /\ lin3w43_face.enterOcc n).
   { destruct (gR r);try discriminate E0.
     - destruct (lin3x05_case.case_one k K M RP) as (OC & Cc). split;[exact (lin3x05_guard.case_cap k K OC)|]. split;[exact Cc|exact (lin3xs4_kid.enter_case n K OC)].
     - assert (Bw:lin3xh1_contact.highW k).
       { destruct RP as [Lo Hi]. split;[exact Lo|]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (lin3e41_tow.dP (lin3e257_measured.lowD k 3))) ltac:(clear;lia) ltac:(clear;lia)) as Pw. cbv zeta. clear - Hi Pw. lia. }
       destruct (lin3xh1_root.facts_w k K M Bw) as (Pr & XA & _). split;[exact XA|]. split;[exact (lin3xj5_kid.high_four k RP)|exact (lin3w43_face.enter_high n K M Pr)]. }
   destruct Occ as (Ca & Cc & En).
   pose proof (lin3xs4_kid.kid_occ_stop n0 z r Sz H Pk SP VQ A0 Cq4 Big Odd Ca Og) as Stop.
   refine (lin3xs4_kid.product_kid_occ n0 z _ _ _ _ _ _ src Sz H B5 En Stop _ (Rows none none) Start Nx).
   exact (kid_head_occ n z F1 mg3 fr3 Sz Cq4 (lin3xt3_head.occ_one n K C12 M Cc Cq4) (Two F1)).
Qed.
