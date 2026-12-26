(* lin3ya4_wide1 (stage lin3ya4; after lin3ya4_rt2.head_carryB and lin3ya4_again1.read_carry): ROW TWO UNPAID AT A DATE 0 mod 4, EVERY PRICE WITH 15 A <= 352 TOPS (lin3xy4_gate.wideRow): THE CHILD'S HEAD, for every stop.
   raises_three : row three may have its deadline one later;   head_carryB : under any root lin3ya4_rt1.RootAny;   read_late : row two read once more, for the root C = 3 mod 4, 15 A <= 352 X.   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_z_v23_chain lin3ya4_prop lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3e705_end lin3f79_base lin3e671_law lin3e714_train lin3e259_index.
From L3 Require lin3ya4_rear0.
From L3 Require lin3e668_law lin3e437_six lin3e554_source lin3f27_fold lin3xu0_row lin3ya8_z_xu8_entry lin3ya6_parts lin3e653_start lin3e565_tail.
From L3 Require lin3ya4_car0 lin3ya4_car2 lin3v06_coarse lin3v05_band.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind lin3xv6_link lin3e35_kap lin3e27_geo.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation EntryB := lin3ya6_parts.EntryB.
Local Notation Pass := lin3ya8_z_xu8_entry.Pass.
Local Notation upperP := lin3e223_place.upperP.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation limit := lin3e714_train.limit.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation none := lin3ya4_prop.none.
Local Opaque lin3e653_start.horizonX lin3e653_start.horizonY lin3e570_row.rowPrice lin3e729_caller.returnFields lin3e653_find.limitAt lin3e671_law.rootDate.
From L3 Require lin3ya4_rt1.
From L3 Require lin3ya4_again1 lin3x05_guard lin3xs6_z_f10_guard lin3ya4_wide0 lin3xy4_gate lin3xy4_rows.
Section Carry.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Lemma K7 : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma raises_three : lin3xy4_gate.wideRow k 0 -> raisedOK k 1.
Proof. intro Wd. exact (lin3xy4_rows.wide_raises n0 0 K7 ltac:(clear -Kz;lia) Wd ltac:(clear -Kz;lia)). Qed.
Section Any.
Variables (u lo:nat) (B:list run->list run) (f:lin3f27_link.front).
Hypothesis Ra : lin3ya4_rt1.RootAny n0 u B f lo.
Theorem head_carryB TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u (mk2 C) hh cb -> C+4<=lastTurn k ->
 lin3xy4_gate.wideRow k 0 -> rU k 0+5<=rM k 0 -> lin3ya4_car0.HeadS none none (lin3ya4_car2.slack k) n (lin3ya4_rt1.overTail k u B (rowsRuns [rowV k 0 false Carry]) TD) hh (6*P+18) cb 22 lin3f27_link.FE.
Proof.
 intros C0 Pass Cq3 Wd Far. destruct Ra as (Ul & _ & _ & Bot). assert (Uc:u<=S C) by lia. pose proof K7 as K.
 unfold lin3ya4_car0.HeadS. cbv zeta. set (q:=lastTurn k). intros U h a t g R Fb Td Pay.
 destruct (Pass _ h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold q in Run,Rw,Low,Up,I. set (ut:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold ut in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-u)<=P0K k+1) by lia. assert (ES:S (q-C)*(P+3)=S (q-u)*(P+3)+lo) by (destruct Ul as [(-> & ->)|(-> & ->)];[lia|replace (S (q-C)) with (S (S (q-S C))) by lia;ring]).
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-u)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:Pnx P+36<=y) by (clear -Low E4 EP F976 C0;unfold Pnx;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0. nia. }
 destruct (Bot (rowsRuns [rowV k 0 false Carry] U) y e Y4 Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2).
 assert (Mx:rM k 0=S (finalK k)) by reflexivity. assert (Xx:rU k 0=x) by reflexivity.
 assert (MP:finalK k+4<=P).
 { destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
   assert (C12:4*finalK k<=C) by (unfold lin3e668_law.finalCall;pose proof (Nat.div_mod_eq (C-12) 4) as Dv;lia). lia. }
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 assert (Hi2:limit P+P+2+(rM k 0-S (rU k 0))*(Pnx P+3)+2*rM k 0+6<=limit (Pnx P)).
 { rewrite Mx,Xx. pose proof (Nat.mul_le_mono_r (S (finalK k)-S x) P (Pnx P+3) ltac:(lia)) as M2. unfold lin3e714_train.limit. rewrite !Nat.pow_2_r. rewrite E2 in *. clear -M2 MP F976. nia. }
 assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 assert (T4:4*(Pnx P+3)<=(rM k 0-S (rU k 0))*(Pnx P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (lin3ya4_wide0.read_wide k 0 K ltac:(lia) Wd 21 f y2 e2 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia) ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;clear -T4 Wy Y4 E2;unfold Pnx in *;lia) ltac:(rewrite Dp;clear -Hi2 Wy Yhi;lia) Mg21)
  as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3). rewrite Dp,Mx,Xx in W3. rewrite Dp in M3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[exact M3|].
 assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
 assert (Xm:x<finalK k) by lia.
 assert (R1:rM k 1<=finalK k/2).
 { change (rM k 1) with (thirdLength x). unfold lin3e565_tail.thirdLength. pose proof (Nat.Div0.mul_div_le (x-9) 4). apply Nat.div_le_lower_bound;lia. }
 assert (Tm:S (finalK k-x)*(Pnx P+3)=(S (finalK k)-S x)*(Pnx P+3)+(Pnx P+3)) by (replace (S (finalK k)-S x) with (finalK k-x) by lia;ring).
 rewrite Sl,Tm. split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q ut. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy W3 ES;lia]|clear -Wy Yhi W3 R1;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q ut;clear -Up Wy W3 R1 ES Ul;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
End Any.
Section Late.
Hypothesis M3 : C mod 4=3.
Hypothesis Hl : (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z.
Local Notation FE := lin3f27_link.FE.
Theorem read_late : lin3xy4_gate.wideRow k 0 -> rU k 0+5<=rM k 0 -> lin3ya4_again1.ReadTwo n0 (rowsRuns [rowV k 0 true Carry]) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+2) FE.
Proof.
 intros Wd Far U y e Y Yhi Fr. pose proof K7 as K. pose proof (lin3ya4_again1.room_two n0 z Kz Z1 M3 y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct (lin3ya4_again1.final_fit n0 z Kz Z1 M3) as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia). assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 destruct (lin3ya4_wide0.read_raised k 0 K ltac:(lia) Wd 21 y e (lin3ya4_again1.raised_here n0 z Kz Z1 M3 Hl) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;lia) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
End Late.
End Carry.
