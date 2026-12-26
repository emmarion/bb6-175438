
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e40_w4 lin3e41_fin lin3e41_tow lin3e512_turn lin3e565_seed lin3e584_row lin3e714_train lin3e716_iter lin3f10_guard lin3f27_fold lin3f27_link lin3h15_e504_hist lin3h15_e505_step lin3h17_e512_turn lin3h22_values lin3h92_meter lin3h94_tail lin3h99_nine lin3i27_grow lin3i31_cert lin3i31_tower lin3i38_kept lin3i38_root lin3i42_link lin3i43_size lin3i48_shape lin3v13_link lin3v20_lfour lin3v20_mid lin3w03_size lin3w08_guard lin3w08_marks lin3w08_root lin3w08_rowg lin3w08_rows lin3w08_turn lin3w09_orbit17 lin3w09_rows17 lin3w10_line lin3w10_size lin3x03_mid lin3x07_lend lin3x07_step.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3f10_guard lin3e221_loop lin3e223_place lin3e137_cnt lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3h15_e505_step lin3h17_e512_turn lin3h22_values.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.

Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation dscG := lin3i31_tower.dscG.
Local Open Scope nat_scope.
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3w09_rows17 lin3w09_orbit17.
Unset Lia Cache.
Unset Nia Cache.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation d2 := (lin3e41_fin.d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Notation bT := (lin3i27_grow.baseT 13 d2 ds).
Local Notation amK := (@lin3h22_values.amountAt true (level 13) 0).
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation up := (upperP (level 13)).
Local Notation Hf := lin3w08_rows.Hf.
Local Notation qf := lin3w08_rows.qf.
Local Notation rowsFree := lin3w10_size.rowsFree.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation QL := (lin3h92_meter.lastTurnL (level 13)).
Local Notation CR := (lin3x03_mid.cutDate lin3w08_root.m17 2).
Local Notation v0 := (lin3x03_mid.cutRow 13 lin3w08_root.m17 2).
Local Notation d0 := (lin3e257_measured.lowD (level 13) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level 13) 0).
Local Notation qe := (lin3v20_lfour.qeFour 13).
Local Notation T := (dP (lin3e584_row.profile (level 13) (S 10))).
Definition cutR (j:nat) : lin3f27_fold.rowD := (ds j,bT j,thirdDate (Hf j)+qf j,lin3w08_marks.Mf j,cutFields (ds j) (bT j) (Hf j) (qf j)).
Definition tieR (j:nat) : lin3f27_fold.rowD := (ds j,bT j,thirdDate (Hf j)+qf j,thirdDate (Hf j)+qf j,cutFields (ds j) (bT j) (Hf j) (qf j)).
Definition lastR : lin3f27_fold.rowD := (ds 11,bT 11,thirdDate 10+0,thirdDate 10+0,cutFields (ds 11) (bT 11) 10 0).
Definition twoR : lin3f27_fold.rowD := (d2,amK,thirdDate (S g2x)+0,S m17,cutFields d2 amK (S g2x) 0).
Definition all17 : list lin3f27_fold.rowD :=
 [twoR;cutR 0;cutR 1;cutR 2;cutR 3;cutR 4;tieR 5;tieR 6;tieR 7;tieR 8;tieR 9;tieR 10;lastR].
Definition fronts17 : list lin3i42_link.gfront :=
 [(FE,3);(FE,3);(FE,3);(F1,3);(FE,3);(F1,3);(FE,3);(FV,3);(FV,3);(FV,3);(FV,3);(F1,3);(F1,3)].
Lemma cut_shape : lin3i38_root.bump ws17=[twoR;cutR 0;cutR 1;cutR 2;cutR 3;cutR 4].
Proof.
 cbv delta [cutR lin3w08_rows.Hf lin3w08_rows.qf lin3w08_marks.Mf twoR ws17 lin3i38_root.bump]. cbv beta iota.
 
 Local Opaque Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields L3.lin3e565_seed.thirdDate.
 reflexivity.
Qed.
Local Transparent Nat.add Nat.mul L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e573_order.valueAt L3.lin3e570_row.rowPrice L3.lin3e570_row.rowIn L3.lin3i38_kept.cutFields L3.lin3e565_seed.thirdDate.
Lemma tie_shape : lin3v20_mid.tieC lt17 qs17=[tieR 5;tieR 6;tieR 7;tieR 8;tieR 9;tieR 10;lastR].
Proof.
 assert (E5:13*4^6-3+597=Hf 5) by (change (4^6) with 4096;unfold lin3w08_rows.Hf;clear;lia).
 assert (E6:13*4^5-3+149=Hf 6) by (change (4^5) with 1024;unfold lin3w08_rows.Hf;clear;lia).
 assert (E7:13*4^4-3+37=Hf 7) by reflexivity.
 assert (E8:13*4^3-3+9=Hf 8) by reflexivity.
 assert (E9:13*4^2-3+2=Hf 9) by reflexivity.
 assert (E10:13*4^1-3+0=Hf 10) by reflexivity.
 assert (E11:13*4^0-3+0=10) by reflexivity.
 unfold tieR,lastR. rewrite <-E5,<-E6,<-E7,<-E8,<-E9,<-E10,<-E11. reflexivity.
Qed.
Lemma ok_mg mg : (1<=mg<=1000)%Z -> lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1).
Proof. unfold lin3f10_guard.rOK. lia. Qed.
Lemma size_two : dP d2=Pnx up. Proof. exact (eq_sym below17). Qed.
Lemma size_zero : dP (ds 0)=Pnx (dP d2). Proof. exact (proj1 chain17). Qed.
Local Notation free mg d r u m v f f' := (forall lo hi,Pnx (dP d)+39<=lo -> hi+rowGrow d r u m+4<=limit (dP d) ->
 lin3i42_link.rowGuardG mg d r u m v f lo hi /\ lin3i42_link.rowFrontG d r u m v f=f').
Lemma free_two mg fr : (1<=mg<=1000)%Z ->
 free mg d2 amK (thirdDate (S g2x)+0) (S m17) (cutFields d2 amK (S g2x) 0) (fr,3) (FE,3).
Proof.
 intros M lo hi Lo Hi. destruct (ok_mg mg M) as [A B]. split.
 - apply (lin3w10_size.mg_free 1 mg);[exact A|exact B|].
   apply (lin3w08_rowg.cut_two _ _ 1 fr lo hi (Nat.add_0_r _) eq_refl ltac:(clear;lia) Lo). clear - Hi. lia.
 - apply lin3w08_guard.front_none. unfold thirdDate. clear. lia.
Qed.
Lemma cut_late j : j<=4 -> thirdDate (Hf j)+qf j<lin3w08_marks.Mf j.
Proof. intro J. do 5 (destruct j as [|j];[clear;unfold lin3w08_marks.Mf,lin3w08_rows.Hf,lin3w08_rows.qf,thirdDate;lia|]). exfalso. clear - J. lia. Qed.
Lemma free_cut mg fr j f' : (1<=mg<=1000)%Z -> j<=4 -> (qf j=0 /\ f'=(FE,3) \/ qf j=3 /\ f'=(F1,3)) ->
 free mg (ds j) (bT j) (thirdDate (Hf j)+qf j) (lin3w08_marks.Mf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3) f'.
Proof.
 intros M J Q lo hi Lo Hi. destruct (ok_mg mg M) as [A B]. pose proof (cut_late j J) as L. split.
 - apply (lin3w10_size.mg_free 1 mg);[exact A|exact B|].
   apply (lin3w08_rowg.cut_rows j 1 fr lo hi J ltac:(clear;lia) Lo). clear - Hi. lia.
 - revert L. generalize (lin3w08_marks.Mf j). intros m L. destruct Q as [[Eq ->]|[Eq ->]];rewrite Eq in *.
   + exact (lin3w08_guard.front_none _ _ _ _ _ _ L).
   + apply lin3w08_guard.front_pair;[exact L|].
     destruct (facts17 j ltac:(clear - J;lia)) as (El & _). rewrite El. pose proof (lin3e40_w4.lamT_ge (S (S j))) as G. clear - G. lia.
Qed.
Lemma tie_room d r u hi : hi+rowGrow d r u u+4<=limit (dP d) -> hi+(u+3*dP d+10)+3<=limit (dP d).
Proof. intro H. pose proof (lin3w03_size.tie_grow d r u) as G. revert H G. generalize (rowGrow d r u u) (limit (dP d)). clear. intros. lia. Qed.
Lemma free_fee mg fr i f' : (1<=mg<=1000)%Z -> 4<=i<=8 -> f'=(match fr with F1 => FE | _ => FV end,3) ->
 free mg (ds (S i)) (bT (S i)) (thirdDate (Hf (S i))+qf (S i)) (thirdDate (Hf (S i))+qf (S i)) (cutFields (ds (S i)) (bT (S i)) (Hf (S i)) (qf (S i))) (fr,3) f'.
Proof.
 intros M J -> lo hi Lo Hi. destruct (ok_mg mg M) as [A B].
 assert (Q:qf (S i)=1).
 { clear - J. do 4 (destruct i as [|i];[exfalso;lia|]). do 5 (destruct i as [|i];[reflexivity|]). exfalso. lia. }
 rewrite Q in *. destruct (lin3w08_rowg.tie_fees i 1 lo hi fr J ltac:(clear;lia) Lo (tie_room _ _ _ _ Hi)) as [G E].
 split;[exact (lin3w10_size.mg_free 1 mg _ _ _ _ _ _ _ _ A B G)|exact E].
Qed.
Lemma free_ten mg : (1<=mg<=1000)%Z ->
 free mg (ds 10) (bT 10) (thirdDate (Hf 10)+qf 10) (thirdDate (Hf 10)+qf 10) (cutFields (ds 10) (bT 10) (Hf 10) (qf 10)) (FV,3) (F1,3).
Proof.
 intros M lo hi Lo Hi. destruct (ok_mg mg M) as [A B]. change (qf 10) with 2 in *.
 destruct (lin3w08_rowg.tie_ten 1 lo hi FV ltac:(discriminate) ltac:(clear;lia) Lo (tie_room _ _ _ _ Hi)) as [G E].
 split;[exact (lin3w10_size.mg_free 1 mg _ _ _ _ _ _ _ _ A B G)|exact E].
Qed.
Lemma free_last mg : (1<=mg<=1000)%Z ->
 free mg (ds 11) (bT 11) (thirdDate 10+0) (thirdDate 10+0) (cutFields (ds 11) (bT 11) 10 0) (F1,3) (F1,3).
Proof.
 intros M lo hi Lo Hi. destruct (ok_mg mg M) as [A B].
 destruct (lin3w08_rowg.tie_last 1 lo hi F1 ltac:(discriminate) ltac:(clear;lia) Lo (tie_room _ _ _ _ Hi)) as [G E].
 split;[exact (lin3w10_size.mg_free 1 mg _ _ _ _ _ _ _ _ A B G)|exact E].
Qed.
Theorem rows_free17 : rowsFree 10 (Pnx up) (F1,3) all17 fronts17.
Proof.
 unfold all17,fronts17,twoR,cutR,tieR,lastR. cbn [lin3w10_size.rowsFree].
 split;[exact size_two|]. split;[exact (free_two 10 F1 ltac:(clear;lia))|]. rewrite <-size_two.
 split;[exact size_zero|]. split;[exact (free_cut 11 FE 0 _ ltac:(clear;lia) ltac:(clear;lia) (or_introl (conj eq_refl eq_refl)))|]. rewrite <-size_zero.
 rewrite (size17 0 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_cut 12 FE 1 _ ltac:(clear;lia) ltac:(clear;lia) (or_introl (conj eq_refl eq_refl)))|].
 rewrite (size17 1 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_cut 13 FE 2 _ ltac:(clear;lia) ltac:(clear;lia) (or_intror (conj eq_refl eq_refl)))|].
 rewrite (size17 2 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_cut 14 F1 3 _ ltac:(clear;lia) ltac:(clear;lia) (or_introl (conj eq_refl eq_refl)))|].
 rewrite (size17 3 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_cut 15 FE 4 _ ltac:(clear;lia) ltac:(clear;lia) (or_intror (conj eq_refl eq_refl)))|].
 rewrite (size17 4 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_fee 16 F1 4 _ ltac:(clear;lia) ltac:(clear;lia) eq_refl)|].
 rewrite (size17 5 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_fee 17 FE 5 _ ltac:(clear;lia) ltac:(clear;lia) eq_refl)|].
 rewrite (size17 6 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_fee 18 FV 6 _ ltac:(clear;lia) ltac:(clear;lia) eq_refl)|].
 rewrite (size17 7 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_fee 19 FV 7 _ ltac:(clear;lia) ltac:(clear;lia) eq_refl)|].
 rewrite (size17 8 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_fee 20 FV 8 _ ltac:(clear;lia) ltac:(clear;lia) eq_refl)|].
 rewrite (size17 9 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_ten 21 ltac:(clear;lia))|].
 rewrite (size17 10 ltac:(clear;lia)).
 split;[reflexivity|]. split;[exact (free_last 22 ltac:(clear;lia))|]. exact I.
Qed.
Lemma date_last : Z.of_nat QL=3659536409%Z.
Proof. change (level 13) with 17. rewrite lin3w08_turn.last17. exact lin3w08_turn.q17_val. Qed.
Lemma date_cut : Z.of_nat CR=3560607386%Z.
Proof. pose proof lin3w08_root.m17_val as V. unfold lin3x03_mid.cutDate. revert V. generalize lin3w08_root.m17. clear. intros. lia. Qed.
Lemma scale_p : Z.of_nat (P0K (level 13))=131712330407%Z. Proof. exact lin3i31_cert.p0_seventeen. Qed.
Lemma four_z a : Z.of_nat (4^a)=(4^Z.of_nat a)%Z. Proof. rewrite Nat2Z.inj_pow. reflexivity. Qed.
Local Notation u17 := (lin3h94_tail.turnsLeftO true (S 13) (lin3v20_lfour.fourH 13)).
Lemma turns17 : (1825895630<=Z.of_nat u17<=1825895645)%Z.
Proof.
 pose proof (lin3w10_size.cntO_bounds (S 13)) as C. pose proof (four_z (S 13+2)) as E.
 change (4^Z.of_nat (S 13+2))%Z with 4294967296%Z in E.
 pose proof date_last as Q.
 assert (Cn:(32928082580<=Z.of_nat (lin3e137_cnt.cntA (S 13) true)<=32928082600)%Z).
 { revert C E. generalize (4^(S 13+2)) (lin3e137_cnt.cntA (S 13) true). clear. intros. lia. }
 pose proof (lin3w10_size.turns_bounds 13) as Tb. cbv zeta in Tb.
 assert (Le:8*QL+40<=lin3e137_cnt.cntA (S 13) true) by (revert Q Cn;generalize QL (lin3e137_cnt.cntA (S 13) true);clear;intros;lia).
 specialize (Tb Le). revert Tb Q Cn. generalize QL (lin3e137_cnt.cntA (S 13) true) u17. clear. intros. lia.
Qed.
Lemma f_val : Z.of_nat (4^(5+10))=1073741824%Z. Proof. rewrite four_z. reflexivity. Qed.
Lemma level17 : level 13=10+7. Proof. reflexivity. Qed.
Lemma numbers17 : lin3w10_line.sizesFour 13 10 CR.
Proof.
 unfold lin3w10_line.sizesFour. pose proof turns17 as U. pose proof date_last as Q. pose proof date_cut as C. pose proof scale_p as P. pose proof f_val as F.
 revert U Q C P F. generalize u17 QL CR (P0K (level 13)) (4^(5+10)). clear. intros. lia.
Qed.
Lemma grow_cons d r u m v ws : rowsGrow ((d,r,u,m,v)::ws)=rowGrow d r u m+rowsGrow ws. Proof. reflexivity. Qed.
Lemma grow_cut j ws : rowsGrow (cutR j::ws)=rowGrow (ds j) (bT j) (thirdDate (Hf j)+qf j) (lin3w08_marks.Mf j)+rowsGrow ws. Proof. apply grow_cons. Qed.
Lemma grow_tie j ws : rowsGrow (tieR j::ws)=rowGrow (ds j) (bT j) (thirdDate (Hf j)+qf j) (thirdDate (Hf j)+qf j)+rowsGrow ws. Proof. apply grow_cons. Qed.
Lemma top17 : T=Pnx (dP (ds 11)).
Proof.
 rewrite <-(lin3i48_shape.scale_top (level 13) 10). change (3+10) with 13. cbn [lin3f27_fold.liftP]. rewrite <-size_two,<-size_zero.
 rewrite (size17 0),(size17 1),(size17 2),(size17 3),(size17 4),(size17 5),(size17 6),(size17 7),(size17 8),(size17 9),(size17 10) by (clear;lia).
 reflexivity.
Qed.
Lemma cut_grow j (t M:Z) : j<=4 -> (Z.of_nat (lin3w08_marks.Mf j)<=Z.of_nat (thirdDate (Hf j)+qf j)+t)%Z -> (Z.of_nat (lin3w08_marks.Mf j)<=M)%Z ->
 (Z.of_nat (rowGrow (ds j) (bT j) (thirdDate (Hf j)+qf j) (lin3w08_marks.Mf j))<=M+t*(Z.of_nat (dP (ds j))+3)+3*Z.of_nat (dP (ds j))+10)%Z.
Proof. intros J A B. exact (lin3w10_size.grow_int _ _ _ _ t M (Nat.lt_le_incl _ _ (cut_late j J)) A B). Qed.
Lemma tie_growZ j : 5<=j<=10 ->
 (Z.of_nat (rowGrow (ds j) (bT j) (thirdDate (Hf j)+qf j) (thirdDate (Hf j)+qf j))<=300000+0*(Z.of_nat (dP (ds j))+3)+3*Z.of_nat (dP (ds j))+10)%Z.
Proof.
 intro J. apply lin3w10_size.grow_int;[apply le_n|clear;lia|].
 do 5 (destruct j as [|j];[exfalso;clear - J;lia|]). do 6 (destruct j as [|j];[unfold lin3w08_rows.Hf,lin3w08_rows.qf,thirdDate;clear;lia|]). exfalso. clear - J. lia.
Qed.
Lemma cut_dates : (Z.of_nat (lin3w08_marks.Mf 0)<=Z.of_nat (thirdDate (Hf 0)+qf 0)+370343 /\ Z.of_nat (lin3w08_marks.Mf 0)<=221044076 /\
 Z.of_nat (lin3w08_marks.Mf 1)<=Z.of_nat (thirdDate (Hf 1)+qf 1)+23098 /\ Z.of_nat (lin3w08_marks.Mf 1)<=55168431 /\
 Z.of_nat (lin3w08_marks.Mf 2)<=Z.of_nat (thirdDate (Hf 2)+qf 2)+1443 /\ Z.of_nat (lin3w08_marks.Mf 2)<=13786331 /\
 Z.of_nat (lin3w08_marks.Mf 3)<=Z.of_nat (thirdDate (Hf 3)+qf 3)+90 /\ Z.of_nat (lin3w08_marks.Mf 3)<=3446219 /\
 Z.of_nat (lin3w08_marks.Mf 4)<=Z.of_nat (thirdDate (Hf 4)+qf 4)+6 /\ Z.of_nat (lin3w08_marks.Mf 4)<=861530)%Z.
Proof. unfold lin3w08_marks.Mf,lin3w08_rows.Hf,lin3w08_rows.qf,thirdDate. repeat split;clear;lia. Qed.
Lemma root_grow : (Z.of_nat (rowGrow d0 r0 CR (S QL))<=3659536410+98929024*(Z.of_nat up+3)+3*Z.of_nat up+10)%Z.
Proof.
 pose proof date_last as DQ. pose proof date_cut as DC.
 apply (lin3w10_size.grow_int d0 r0 CR (S QL) 98929024 3659536410);revert DQ DC;generalize QL CR;clear;intros;lia.
Qed.
Lemma two_grow : (Z.of_nat (rowGrow d2 amK (thirdDate (S g2x)+0) (S m17))<=890151844+5975531*(Z.of_nat (dP d2)+3)+3*Z.of_nat (dP d2)+10)%Z.
Proof. apply lin3w10_size.grow_int;unfold thirdDate;clear;lia. Qed.
Lemma last_grow : (Z.of_nat (rowGrow (ds 11) (bT 11) (thirdDate 10+0) (thirdDate 10+0))<=300000+0*(Z.of_nat (dP (ds 11))+3)+3*Z.of_nat (dP (ds 11))+10)%Z.
Proof. apply lin3w10_size.grow_int;[apply le_n|clear;lia|unfold thirdDate;clear;lia]. Qed.
Lemma up_big : (Z.of_nat up>=1000000000000)%Z.
Proof. pose proof scale_p as SP. rewrite (lin3i43_size.up_eq (level 13)). revert SP. generalize (P0K (level 13)). clear. intros. lia. Qed.
Lemma chain_arith (p a b c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 g gr g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11:nat) :
 (Z.of_nat p>=1000000000000 -> Z.of_nat a=4*Z.of_nat p+8 -> Z.of_nat b=4*Z.of_nat a+8 -> Z.of_nat c0=4*Z.of_nat b+8 -> Z.of_nat c1=4*Z.of_nat c0+8 ->
 Z.of_nat c2=4*Z.of_nat c1+8 -> Z.of_nat c3=4*Z.of_nat c2+8 -> Z.of_nat c4=4*Z.of_nat c3+8 -> Z.of_nat c5=4*Z.of_nat c4+8 -> Z.of_nat c6=4*Z.of_nat c5+8 ->
 Z.of_nat c7=4*Z.of_nat c6+8 -> Z.of_nat c8=4*Z.of_nat c7+8 -> Z.of_nat c9=4*Z.of_nat c8+8 -> Z.of_nat c10=4*Z.of_nat c9+8 ->
 Z.of_nat gr<=3659536410+98929024*(Z.of_nat p+3)+3*Z.of_nat p+10 -> Z.of_nat g<=890151844+5975531*(Z.of_nat a+3)+3*Z.of_nat a+10 ->
 Z.of_nat g0<=221044076+370343*(Z.of_nat b+3)+3*Z.of_nat b+10 -> Z.of_nat g1<=55168431+23098*(Z.of_nat c0+3)+3*Z.of_nat c0+10 ->
 Z.of_nat g2<=13786331+1443*(Z.of_nat c1+3)+3*Z.of_nat c1+10 -> Z.of_nat g3<=3446219+90*(Z.of_nat c2+3)+3*Z.of_nat c2+10 ->
 Z.of_nat g4<=861530+6*(Z.of_nat c3+3)+3*Z.of_nat c3+10 -> Z.of_nat g5<=300000+0*(Z.of_nat c4+3)+3*Z.of_nat c4+10 ->
 Z.of_nat g6<=300000+0*(Z.of_nat c5+3)+3*Z.of_nat c5+10 -> Z.of_nat g7<=300000+0*(Z.of_nat c6+3)+3*Z.of_nat c6+10 ->
 Z.of_nat g8<=300000+0*(Z.of_nat c7+3)+3*Z.of_nat c7+10 -> Z.of_nat g9<=300000+0*(Z.of_nat c8+3)+3*Z.of_nat c8+10 ->
 Z.of_nat g10<=300000+0*(Z.of_nat c9+3)+3*Z.of_nat c9+10 -> Z.of_nat g11<=300000+0*(Z.of_nat c10+3)+3*Z.of_nat c10+10 ->
 (g+(g0+(g1+(g2+(g3+(g4+(g5+(g6+(g7+(g8+(g9+(g10+(g11+0))))))))))))+gr<=8*Pnx c10)%nat)%Z.
Proof. unfold Pnx. intros. lia. Qed.
Lemma pnx_z a b : b=Pnx a -> Z.of_nat b=(4*Z.of_nat a+8)%Z. Proof. intros ->. unfold Pnx. lia. Qed.
Lemma size_z j : j<=30 -> Z.of_nat (dP (ds (S j)))=(4*Z.of_nat (dP (ds j))+8)%Z.
Proof. intro J. apply pnx_z. exact (eq_sym (size17 j J)). Qed.
Lemma grow_all : rowsGrow all17=rowGrow d2 amK (thirdDate (S g2x)+0) (S m17)+(rowsGrow [cutR 0;cutR 1;cutR 2;cutR 3;cutR 4;tieR 5;tieR 6;tieR 7;tieR 8;tieR 9;tieR 10;lastR]).
Proof. apply grow_cons. Qed.
Lemma grow_last : rowsGrow [lastR]=rowGrow (ds 11) (bT 11) (thirdDate 10+0) (thirdDate 10+0)+0.
Proof. apply grow_cons. Qed.
Lemma chain_size : rowsGrow all17+rowGrow d0 r0 CR (S QL)<=8*T.
Proof.
 rewrite top17,grow_all,!grow_cut,!grow_tie,grow_last. destruct cut_dates as (A0 & B0 & A1 & B1 & A2 & B2 & A3 & B3 & A4 & B4).
 apply (chain_arith up (dP d2) (dP (ds 0)) (dP (ds 1)) (dP (ds 2)) (dP (ds 3)) (dP (ds 4)) (dP (ds 5)) (dP (ds 6)) (dP (ds 7)) (dP (ds 8)) (dP (ds 9)) (dP (ds 10)) (dP (ds 11))).
 - exact up_big.
 - exact (pnx_z _ _ size_two).
 - exact (pnx_z _ _ size_zero).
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
 - exact root_grow.
 - exact two_grow.
 - exact (cut_grow 0 _ _ ltac:(clear;lia) A0 B0).
 - exact (cut_grow 1 _ _ ltac:(clear;lia) A1 B1).
 - exact (cut_grow 2 _ _ ltac:(clear;lia) A2 B2).
 - exact (cut_grow 3 _ _ ltac:(clear;lia) A3 B3).
 - exact (cut_grow 4 _ _ ltac:(clear;lia) A4 B4).
 - exact (tie_growZ 5 ltac:(clear;lia)).
 - exact (tie_growZ 6 ltac:(clear;lia)).
 - exact (tie_growZ 7 ltac:(clear;lia)).
 - exact (tie_growZ 8 ltac:(clear;lia)).
 - exact (tie_growZ 9 ltac:(clear;lia)).
 - exact (tie_growZ 10 ltac:(clear;lia)).
 - exact last_grow.
Qed.
Definition rootGuard17 : Prop :=
 lin3v13_link.rowGuardV 9 d0 r0 CR (lin3e259_index.markerAt 2 CR) (S QL) v0 (F1,3) (qe-27+2*13+1) qe /\
 0<lin3e716_iter.savedCount d0 r0 CR (lin3e259_index.markerAt 2 CR) (S QL-CR).
Theorem root_window17 : Pnx (dP d0)+39<=qe-27+2*13+1 /\ qe+rowGrow d0 r0 CR (S QL)+3<=limit (dP d0).
Proof. exact (lin3w10_line.root_window 13 10 CR all17 level17 numbers17 chain_size). Qed.
Lemma front_two n m : lin3x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3).
Proof.
 assert (E:lin3x03_mid.cutRow n m 2=@advance true (level n) (S (2*((2*m+4)+2))) (@advance true (level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true (level n) (2*m+4))))) by reflexivity.
 rewrite E,(lin3h99_nine.two_adv (level n) (2*((2*m+4)+2)) _ ((2*m+4)+2)). reflexivity.
Qed.
Lemma shape17 wz : lin3v20_mid.midRows lt17 qs17 ws17 wz -> wz=all17.
Proof. intros (E & _). rewrite E,cut_shape,tie_shape. reflexivity. Qed.
Theorem guards17_from : rootGuard17 ->
 lin3x07_step.lineRowsV 13 CR v0 (S QL) 10 F1 qe (lin3v20_mid.midRows lt17 qs17 ws17).
Proof.
 exact (lin3w10_line.line_rows_four 13 10 CR v0 all17 level17 numbers17 chain_size (lin3v20_mid.midRows lt17 qs17 ws17) fronts17 (F1,3) 3
  shape17 eq_refl (front_two 13 lin3w08_root.m17) rows_free17 eq_refl).
Qed.
