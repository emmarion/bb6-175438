
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e318_three lin3e35_kap lin3e41_fin lin3e41_tow lin3e565_seed lin3e584_row lin3e83_law lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h22_values lin3h92_meter lin3i27_grow lin3i31_tower lin3i37_inst lin3i38_kept lin3i38_root lin3i42_link lin3i43_rows lin3i43_size lin3v20_mid lin3w10_size lin3x11_rest lin3x11_root lin3x11_turn lin3x12_guard lin3x12_orbit lin3x12_rows.
From L3 Require Import lin3e83_law.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.

Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation dscG := lin3i31_tower.dscG.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cutFields := lin3i38_kept.cutFields.
From L3 Require Import lin3x12_orbit.
Local Notation ka := (level 17).
Local Notation d2 := (lin3e41_fin.d3K (level 17) 29 29 0).
Local Notation ds := (dscG (level 17)).
Local Notation bT := (lin3i27_grow.baseT 17 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 17) 0).
Local Notation m21 := lin3x11_root.m21.
Local Notation Hf := lin3x12_rows.Hf.
Local Notation qf := lin3x12_rows.qf.
Local Notation Mf := lin3x12_rows.Mf.
Local Notation dt := lin3x12_rows.dt.
Local Notation h2x := lin3x12_rows.h2x.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation up := (upperP (level 17)).
Local Notation rowsFree := lin3w10_size.rowsFree.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation freeG := lin3x12_guard.freeG.
Local Notation T21 := (dP (lin3e584_row.profile (level 17) 15)).
Local Notation QL := (lin3h92_meter.lastTurnL (level 17)).
Local Notation root21 := (rowGrow (lin3e257_measured.lowD (level 17) 3) (@lin3h15_e504_hist.due true (level 17) 0) (4*m21+14) (S QL)).
Local Opaque lin3x11_root.m21 lin3e39_inst.lamT Z.pow.
Definition tieRow21 (j:nat) : lin3f27_fold.rowD := (ds j,bT j,thirdDate (Hf j)+qf j,thirdDate (Hf j)+qf j,cutFields (ds j) (bT j) (Hf j) (qf j)).
Definition two21R : lin3f27_fold.rowD := (d2,amK,thirdDate h2x+2,S m21,cutFields d2 amK h2x 2).
Definition all21 : list lin3f27_fold.rowD :=
 [two21R;cutRow21 0;cutRow21 1;cutRow21 2;cutRow21 3;cutRow21 4;cutRow21 5;cutRow21 6;cutRow21 7;tieRow21 8;tieRow21 9;tieRow21 10;tieRow21 11;tieRow21 12;tieRow21 13;tieRow21 14;tieRow21 15].
Definition fronts21 : list lin3i42_link.gfront := [(F1,3);(FV,3);(F1,3);(FV,3);(F1,3);(F1,3);(F1,3);(FE,3);(F1,3);(FE,3);(FV,3);(FV,3);(FV,3);(FV,3);(FV,3);(F1,3);(F1,3)].
Lemma tie_shape21 : lin3v20_mid.tieC lt21 qs21=[tieRow21 8;tieRow21 9;tieRow21 10;tieRow21 11;tieRow21 12;tieRow21 13;tieRow21 14;tieRow21 15].
Proof.
 assert (E8:13*4^7-3+2389=Hf 8) by (symmetry;split_h 8 7 16384%Z).
 assert (E9:13*4^6-3+597=Hf 9) by (symmetry;split_h 9 6 4096%Z).
 assert (E10:13*4^5-3+149=Hf 10) by (symmetry;split_h 10 5 1024%Z).
 assert (E11:13*4^4-3+37=Hf 11) by (symmetry;split_h 11 4 256%Z).
 assert (E12:13*4^3-3+9=Hf 12) by (symmetry;split_h 12 3 64%Z).
 assert (E13:13*4^2-3+2=Hf 13) by (symmetry;split_h 13 2 16%Z).
 assert (E14:13*4^1-3+0=Hf 14) by (symmetry;split_h 14 1 4%Z).
 assert (E15:13*4^0-3+0=Hf 15) by (symmetry;split_h 15 0 1%Z).
 unfold tieRow21. rewrite <-E8,<-E9,<-E10,<-E11,<-E12,<-E13,<-E14,<-E15. reflexivity.
Qed.
Lemma cut_shape21 : lin3i38_root.bump ws21=[two21R;cutRow21 0;cutRow21 1;cutRow21 2;cutRow21 3;cutRow21 4;cutRow21 5;cutRow21 6;cutRow21 7].
Proof. reflexivity. Qed.
Lemma shape21w wz : lin3v20_mid.midRows lt21 qs21 ws21 wz -> wz=all21.
Proof. intros (E & _). rewrite E,cut_shape21,tie_shape21. reflexivity. Qed.
Lemma free_two21 mg fr : (1<=mg<=1000)%Z -> freeG mg d2 amK (thirdDate h2x+2) (S m21) (cutFields d2 amK h2x 2) (fr,3) (F1,3).
Proof.
 intro Mg. destruct two_late as [Big Lt]. destruct (lin3i43_rows.coord2 ka 29 29 0) as (El & Ek & Ep).
 assert (Dh:dh d2<=60) by (change (dh d2) with (ka+7);unfold level;clear;lia).
 assert (K7:7<=ka) by (unfold level;clear;lia).
 pose proof lin3x12_rows.base_two21 as B. rewrite lam3_T,(kap3K_T ka) in B.
 assert (Dd:thirdDate h2x+2=lin3x12_rows.dt2) by reflexivity.
 assert (Half:lin3x12_rows.dt2/2-2+2<=lin3x12_rows.dt2/2).
 { pose proof (Nat.div_le_mono 4 lin3x12_rows.dt2 2 ltac:(clear;lia)) as X. change (4/2) with 2 in X.
   assert (Y:4<=lin3x12_rows.dt2) by (rewrite <-Dd;unfold thirdDate;clear;lia). specialize (X Y). revert X. generalize (lin3x12_rows.dt2/2). clear. intros. lia. }
 refine (lin3x12_guard.cut_free ka 1 d2 _ _ h2x 2 K7 El Ek Ep lin3x12_rows.rect_two21d (S m21) (lin3x12_rows.dt2/2-2) _ mg fr ltac:(clear;unfold level;lia) ltac:(clear;lia)
  (lin3e318_three.middle_rapid ka 29 29 0 ltac:(clear;unfold level;lia)) (lin3i37_inst.lined_d3 ka 29 29 0 ltac:(clear;unfold level;lia)) compatible21
  (age21 d2 1 _ _ Dh Big) lin3x12_rows.toll_two21 (Nat.lt_lt_succ_r _ _ Lt) _ Half B lin3x12_rows.first_two21 _ Mg).
 - replace (S m21-1) with m21 by (generalize m21;clear;intros;lia). exact lin3x12_rows.under_two21.
 - pose proof lin3x12_rows.h2v as H. unfold thirdDate,level. revert H. generalize h2x. clear. intros. lia.
Qed.
Lemma free_cut21 mg fr j : (1<=mg<=1000)%Z -> j<=7 ->
 freeG mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (Mf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) (lin3x12_guard.cutFront (qf j),3).
Proof.
 intros Mg J. destruct (late21 j J) as [Big Lt]. destruct (lin3x12_rows.coords j) as (El & Ek & Ep). destruct (facts21 j J) as (_ & Ra & Li & Co & Dh).
 assert (K7:7<=ka) by (unfold level;clear;lia). pose proof (rect21 j ltac:(clear - J;lia)) as R. pose proof (lin3x12_rows.row_base j ltac:(clear - J;lia)) as B.
 pose proof (lin3x12_rows.tolls21 j J) as Tl. pose proof (lin3x12_rows.under21 j J) as Un. pose proof (lin3x12_rows.first21 j J) as Fi.
 assert (Hh:300<=Hf j).
 { pose proof (lin3x12_rows.hv j) as H. revert H. generalize (Hf j). intros a. do 8 (destruct j as [|j];[cbn [lin3x12_rows.hz];clear;intros;lia|]). exfalso. clear - J. lia. }
 assert (Half:dt j/2-2+2<=dt j/2).
 { pose proof (Nat.div_le_mono 4 (dt j) 2 ltac:(clear;lia)) as X. change (4/2) with 2 in X.
   assert (Y:4<=dt j) by (unfold lin3x12_rows.dt,thirdDate;clear;lia). specialize (X Y). revert X. generalize (dt j/2). clear. intros. lia. }
 rewrite (lin3i27_grow.baseT_low 17 d2 ds j) in B,Tl,Un |- *.
 refine (lin3x12_guard.cut_free ka (S (S j)) (ds j) _ _ (Hf j) (qf j) K7 El Ek Ep R (Mf j) (dt j/2-2) _ mg fr ltac:(clear - J;unfold level;lia) (quota21 j)
  Ra Li Co (age21 _ _ _ _ Dh Big) Tl Lt Un Half B Fi _ Mg).
 unfold thirdDate,level. clear - Hh J. lia.
Qed.
Lemma free_tie21 mg fr j : (1<=mg<=1000)%Z -> 8<=j<=15 -> lin3x12_guard.tieIn (qf j) fr ->
 freeG mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (thirdDate (Hf j)+qf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) (lin3x12_guard.tieFront (qf j) fr,3).
Proof.
 intros Mg J Q. destruct (lin3x12_rows.coords j) as (El & Ek & Ep). pose proof (rect21 j ltac:(clear - J;lia)) as R.
 rewrite (lin3i27_grow.baseT_low 17 d2 ds j).
 exact (lin3x12_guard.tie_free ka (S (S j)) (ds j) _ _ (Hf j) (qf j) ltac:(unfold level;clear;lia) El Ek Ep R mg fr Q Mg).
Qed.
Theorem rows_free21 : rowsFree 10 (Pnx up) (F1,3) all21 fronts21.
Proof.
 unfold all21,fronts21,two21R,cutRow21,tieRow21. cbn [lin3w10_size.rowsFree].
 split;[exact (eq_sym below21)|]. split;[exact (free_two21 10 F1 ltac:(clear;lia))|]. rewrite below21.
 split;[exact (proj1 chain21)|]. split;[exact (free_cut21 11 F1 0 ltac:(clear;lia) ltac:(clear;lia))|]. rewrite <-(proj1 chain21 : dP (ds 0)=Pnx (dP d2)).
 rewrite (size21 0 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 12 FV 1 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 1 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 13 F1 2 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 2 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 14 FV 3 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 3 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 15 F1 4 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 4 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 16 F1 5 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 5 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 17 F1 6 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 6 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_cut21 18 FE 7 ltac:(clear;lia) ltac:(clear;lia))|].
 rewrite (size21 7 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 19 F1 8 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 8 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 20 FE 9 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 9 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 21 FV 10 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 10 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 22 FV 11 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 11 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 23 FV 12 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 12 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 24 FV 13 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 13 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 25 FV 14 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 rewrite (size21 14 ltac:(clear;lia)). split;[reflexivity|]. split;[exact (free_tie21 26 F1 15 ltac:(clear;lia) ltac:(clear;lia) ltac:(first [exact I|discriminate]))|].
 exact I.
Qed.
Lemma pnx_z a b : b=Pnx a -> Z.of_nat b=(4*Z.of_nat a+8)%Z. Proof. intros ->. unfold Pnx. lia. Qed.
Lemma size_z j : j<=30 -> Z.of_nat (dP (ds (S j)))=(4*Z.of_nat (dP (ds j))+8)%Z.
Proof. intro J. apply pnx_z. exact (eq_sym (size21 j J)). Qed.
Definition gz (j:nat) : Z := match j with 0 => 94807581%Z | 1 => 5913070%Z | 2 => 369373%Z | 3 => 23083%Z | 4 => 1442%Z | 5 => 90%Z | 6 => 5%Z | 7 => 1%Z | 8 => 0%Z | 9 => 0%Z | 10 => 0%Z | 11 => 0%Z | 12 => 0%Z | 13 => 0%Z | 14 => 0%Z | 15 => 0%Z | _ => 0%Z end.
Lemma cut_grow j : j<=7 -> (Z.of_nat (rowGrow (ds j) (bT j) (thirdDate (Hf j)+qf j) (Mf j))<=lin3x12_rows.mz j+gz j*(Z.of_nat (dP (ds j))+3)+3*Z.of_nat (dP (ds j))+10)%Z.
Proof.
 intro J. destruct (late21 j J) as [_ Lt]. pose proof (lin3x12_rows.tv j ltac:(clear - J;lia)) as T. pose proof (lin3x12_rows.mv j ltac:(clear - J;lia)) as M.
 change (dt j) with (thirdDate (Hf j)+qf j) in T.
 apply lin3w10_size.grow_int;[exact (Nat.lt_le_incl _ _ Lt)| |rewrite M;apply Z.le_refl]. rewrite T,M.
 do 8 (destruct j as [|j];[discriminate|]). exfalso. clear - J. lia.
Qed.
Lemma tie_grow j : 8<=j<=15 -> (Z.of_nat (rowGrow (ds j) (bT j) (thirdDate (Hf j)+qf j) (thirdDate (Hf j)+qf j))<=1000000+0*(Z.of_nat (dP (ds j))+3)+3*Z.of_nat (dP (ds j))+10)%Z.
Proof.
 intro J. pose proof (lin3x12_rows.tv j ltac:(clear - J;lia)) as T. change (dt j) with (thirdDate (Hf j)+qf j) in T.
 apply lin3w10_size.grow_int;[apply le_n|clear;lia|]. rewrite T.
 do 8 (destruct j as [|j];[exfalso;clear - J;lia|]). do 8 (destruct j as [|j];[discriminate|]). exfalso. clear - J. lia.
Qed.
Lemma two_grow : (Z.of_nat (rowGrow d2 amK (thirdDate h2x+2) (S m21))<=227878872971+1529736068*(Z.of_nat (dP d2)+3)+3*Z.of_nat (dP d2)+10)%Z.
Proof.
 pose proof lin3x12_rows.h2v as H. pose proof lin3x11_root.m21_val as M.
 apply lin3w10_size.grow_int;unfold thirdDate;revert H M;generalize h2x m21;clear;intros;lia.
Qed.
Lemma root_grow : (Z.of_nat root21<=936841322247+25325830353*(Z.of_nat up+3)+3*Z.of_nat up+10)%Z.
Proof.
 pose proof lin3x11_rest.date21 as Q. pose proof lin3x11_root.m21_val as M.
 apply lin3w10_size.grow_int;revert Q M;generalize QL m21;clear;intros;lia.
Qed.
Lemma up_big : (Z.of_nat up>=33718356585000)%Z.
Proof.
 pose proof lin3x11_turn.scale21 as P. change (lin3e83_law.pK 21) with (Z.of_nat (P0K (level 17))) in P. rewrite (lin3i43_size.up_eq (level 17)).
 revert P. generalize (P0K (level 17)). clear. intros. lia.
Qed.
Lemma top21 : T21=Pnx (dP (ds 15)).
Proof. rewrite (size21 15 ltac:(clear;lia)). reflexivity. Qed.
Lemma chain_arith (p a c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 g gr g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15:nat) :
 (Z.of_nat p>=33718356585000 -> Z.of_nat a=4*Z.of_nat p+8 -> Z.of_nat c0=4*Z.of_nat a+8 -> Z.of_nat c1=4*Z.of_nat c0+8 -> Z.of_nat c2=4*Z.of_nat c1+8 -> Z.of_nat c3=4*Z.of_nat c2+8 -> Z.of_nat c4=4*Z.of_nat c3+8 -> Z.of_nat c5=4*Z.of_nat c4+8 -> Z.of_nat c6=4*Z.of_nat c5+8 -> Z.of_nat c7=4*Z.of_nat c6+8 -> Z.of_nat c8=4*Z.of_nat c7+8 -> Z.of_nat c9=4*Z.of_nat c8+8 -> Z.of_nat c10=4*Z.of_nat c9+8 -> Z.of_nat c11=4*Z.of_nat c10+8 -> Z.of_nat c12=4*Z.of_nat c11+8 -> Z.of_nat c13=4*Z.of_nat c12+8 -> Z.of_nat c14=4*Z.of_nat c13+8 -> Z.of_nat c15=4*Z.of_nat c14+8 ->
 Z.of_nat gr<=936841322247+25325830353*(Z.of_nat p+3)+3*Z.of_nat p+10 -> Z.of_nat g<=227878872971+1529736068*(Z.of_nat a+3)+3*Z.of_nat a+10 -> Z.of_nat g0<=56587284223+94807581*(Z.of_nat c0+3)+3*Z.of_nat c0+10 -> Z.of_nat g1<=14123119158+5913070*(Z.of_nat c1+3)+3*Z.of_nat c1+10 -> Z.of_nat g2<=3529301519+369373*(Z.of_nat c2+3)+3*Z.of_nat c2+10 -> Z.of_nat g3<=882233034+23083*(Z.of_nat c3+3)+3*Z.of_nat c3+10 -> Z.of_nat g4<=220552485+1442*(Z.of_nat c4+3)+3*Z.of_nat c4+10 -> Z.of_nat g5<=55137758+90*(Z.of_nat c5+3)+3*Z.of_nat c5+10 -> Z.of_nat g6<=13784414+5*(Z.of_nat c6+3)+3*Z.of_nat c6+10 -> Z.of_nat g7<=3446100+1*(Z.of_nat c7+3)+3*Z.of_nat c7+10 -> Z.of_nat g8<=1000000+0*(Z.of_nat c8+3)+3*Z.of_nat c8+10 -> Z.of_nat g9<=1000000+0*(Z.of_nat c9+3)+3*Z.of_nat c9+10 -> Z.of_nat g10<=1000000+0*(Z.of_nat c10+3)+3*Z.of_nat c10+10 -> Z.of_nat g11<=1000000+0*(Z.of_nat c11+3)+3*Z.of_nat c11+10 -> Z.of_nat g12<=1000000+0*(Z.of_nat c12+3)+3*Z.of_nat c12+10 -> Z.of_nat g13<=1000000+0*(Z.of_nat c13+3)+3*Z.of_nat c13+10 -> Z.of_nat g14<=1000000+0*(Z.of_nat c14+3)+3*Z.of_nat c14+10 -> Z.of_nat g15<=1000000+0*(Z.of_nat c15+3)+3*Z.of_nat c15+10 ->
 (g+(g0+(g1+(g2+(g3+(g4+(g5+(g6+(g7+(g8+(g9+(g10+(g11+(g12+(g13+(g14+(g15+0))))))))))))))))+gr<=8*Pnx c15)%nat)%Z.
Proof. unfold Pnx. intros. lia. Qed.
Lemma grow_cons d r u m v ws : rowsGrow ((d,r,u,m,v)::ws)=rowGrow d r u m+rowsGrow ws. Proof. reflexivity. Qed.
Theorem grow21 : rowsGrow all21+root21<=8*T21.
Proof.
 rewrite top21. unfold all21,two21R,cutRow21,tieRow21. rewrite !grow_cons. change (rowsGrow []) with 0.
 apply (chain_arith up (dP d2) (dP (ds 0)) (dP (ds 1)) (dP (ds 2)) (dP (ds 3)) (dP (ds 4)) (dP (ds 5)) (dP (ds 6)) (dP (ds 7)) (dP (ds 8)) (dP (ds 9)) (dP (ds 10)) (dP (ds 11)) (dP (ds 12)) (dP (ds 13)) (dP (ds 14)) (dP (ds 15))).
 - exact up_big.
 - exact (pnx_z _ _ (eq_sym below21)).
 - exact (pnx_z _ _ (proj1 chain21)).
 - exact (size_z 0 ltac:(clear;lia)).
 - exact (size_z 1 ltac:(clear;lia)).
 - exact (size_z 2 ltac:(clear;lia)).
 - exact (size_z 3 ltac:(clear;lia)).
 - exact (size_z 4 ltac:(clear;lia)).
 - exact (size_z 5 ltac:(clear;lia)).
 - exact (size_z 6 ltac:(clear;lia)).
 - exact (size_z 7 ltac:(clear;lia)).
 - exact (size_z 8 ltac:(clear;lia)).
 - exact (size_z 9 ltac:(clear;lia)).
 - exact (size_z 10 ltac:(clear;lia)).
 - exact (size_z 11 ltac:(clear;lia)).
 - exact (size_z 12 ltac:(clear;lia)).
 - exact (size_z 13 ltac:(clear;lia)).
 - exact (size_z 14 ltac:(clear;lia)).
 - exact root_grow.
 - exact two_grow.
 - exact (cut_grow 0 ltac:(clear;lia)).
 - exact (cut_grow 1 ltac:(clear;lia)).
 - exact (cut_grow 2 ltac:(clear;lia)).
 - exact (cut_grow 3 ltac:(clear;lia)).
 - exact (cut_grow 4 ltac:(clear;lia)).
 - exact (cut_grow 5 ltac:(clear;lia)).
 - exact (cut_grow 6 ltac:(clear;lia)).
 - exact (cut_grow 7 ltac:(clear;lia)).
 - exact (tie_grow 8 ltac:(clear;lia)).
 - exact (tie_grow 9 ltac:(clear;lia)).
 - exact (tie_grow 10 ltac:(clear;lia)).
 - exact (tie_grow 11 ltac:(clear;lia)).
 - exact (tie_grow 12 ltac:(clear;lia)).
 - exact (tie_grow 13 ltac:(clear;lia)).
 - exact (tie_grow 14 ltac:(clear;lia)).
 - exact (tie_grow 15 ltac:(clear;lia)).
Qed.
Theorem last21 : List.last fronts21 (F1,3)=(F1,3). Proof. reflexivity. Qed.
Theorem count21w : length all21=3+14. Proof. reflexivity. Qed.
