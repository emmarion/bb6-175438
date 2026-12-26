(* lin3ya4_car4, by hand (stage lin3ya4): ROW TWO CARRIES (unpaid at a date 0 mod 4), row three paid: THE CHILD STEP, for every stop.
   carry_cross : from the paid rows below row three the machine arrives at the First root over  rowV k 0 Carry :: raised rows  (the second half of lin3xv6_entry.entry_carry), and from there at the child site of any RearLaw.
   head_carry  : stop, First root (lin3ya4_car3.first_read), row two read as Carry (lin3ya4_car1.carry_read): a HeadS with the slack of lin3ya4_car2.
   gen_carry   : the step of the level.
   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3ya8_z_xs4_kid lin3ya4_prop lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3e786_test lin3e83_law lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3e671_law lin3e714_train lin3e259_index.
From L3 Require lin3x48_gstop lin3ya4_rear0.
From L3 Require lin3e671_law lin3e668_law lin3e437_six lin3e554_source lin3e766_view lin3e786_test lin3f27_fold lin3f34_rows lin3i22_rear lin3i48_shape lin3i49_final lin3v05_end lin3xi2_seed lin3xi2_visit lin3xi2_spent lin3xu0_row lin3xu0_walk lin3ya8_z_xu8_entry lin3ya6_parts lin3e572_depth lin3e572_real lin3e653_start lin3e565_tail.
From L3 Require lin3ya4_car0 lin3ya4_car1 lin3ya4_car2 lin3ya4_car3 lin3xs4_roots lin3xw1_rows lin3v23_low lin3v06_coarse lin3v05_band lin3xv6_cover lin3ya4_prop lin3v19_hbot lin3xs6_z_v23_chain.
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
Definition carryTail k (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop :=
 fun U => TD (lin3ya4_rear0.rearOf k (rootDate k) (mk2 (rootDate k)) (lin3xi2_seed.bottomB k (rowsRuns [rowV k 0 false Carry] U))).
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
Lemma k7c : 7<=k. Proof. clear -Kz. lia. Qed.
Theorem carry_cross TD ws : lin3ya4_rear0.RearLaw n TD -> lin3e695_law.rootFirst k C -> Good k 0 -> kindOf k 0=Carry -> Good k 1 -> kindOf k 1=Paid ->
 ws=rowV k 1 true Paid::lin3xw1_rows.kidVs k 2 (S z) -> lin3ya4_car0.CrossG n (carryTail k TD) (rowV k 1 false Paid::lin3xw1_rows.kidVs k 2 (S z)) ws.
Proof.
 intros Law First G0 Cy G1 Pd -> X0 mid Bt. pose proof k7c as K.
 destruct G0 as (_ & F2 & _). rewrite Cy in F2. destruct G1 as (_ & F3 & _). rewrite Pd in F3. destruct F3 as (Yh & Pr).
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pr).
 set (A:=rowsRuns (lin3xw1_rows.kidVs k 2 (S z)) X0).
 assert (Row:forall b,rowsRuns (rowV k 1 b Paid::lin3xw1_rows.kidVs k 2 (S z)) X0=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns ([rowV k 0 false Carry]++(rowV k 1 true Paid::lin3xw1_rows.kidVs k 2 (S z))) X0).
 { rewrite lin3f34_rows.rowsRuns_app,(Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 rewrite lin3f34_rows.rowsRuns_app in Ar,Re.
 destruct (proj2 (lin3xs4_roots.first_law n0 z Kz lin3f27_link.FE First) _ m1 (conj Ar (conj Re Logic.I))) as (edge & Go & Site).
 unfold lin3xs4_product.rearOf,lin3xs4_product.baseOf,lin3xs4_roots.firstR in Site. cbn [lin3xs4_product.rU lin3xs4_product.rH lin3xs4_product.rPay lin3xs4_product.rSv] in Site.
 rewrite <-lin3ya4_car3.bottom_slot in Site.
 destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
Qed.
Theorem head_carry TD hh cb f : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD C (mk2 C) hh cb -> lin3ya4_car3.lawB (lin3xi2_seed.bottomB k) f k (3*P+9) -> C+4<=lastTurn k ->
 Good k 0 -> kindOf k 0=Carry -> rU k 0+5<=rM k 0 -> lin3ya4_car0.HeadS none none (lin3ya4_car2.slack k) n (carryTail k TD) hh (6*P+18) cb 22 lin3f27_link.FE.
Proof.
 intros C0 Pass Bot Cq3 G0 Cy Far. pose proof k7c as K.
 unfold lin3ya4_car0.HeadS. cbv zeta. set (q:=lastTurn k). intros U h a t g R Fb Td Pay.
 destruct (Pass _ h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold q in Run,Rw,Low,Up,I. set (uu:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold uu in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-C)<=P0K k+1) by lia.
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-C)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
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
 destruct (lin3ya4_car1.carry_read k 0 K ltac:(lia) G0 Cy 21 f y2 e2 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) Far ltac:(lia) ltac:(rewrite Dp;clear -Wy Y4 E2;unfold Pnx in *;lia) ltac:(rewrite Dp;clear -Hi2 Wy Yhi;lia) Mg21)
  as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3). rewrite Dp,Mx,Xx in W3. rewrite Dp in M3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[exact M3|].
 assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
 assert (Xm:x<finalK k) by lia.
 assert (R1:rM k 1<=finalK k/2).
 { change (rM k 1) with (thirdLength x). unfold lin3e565_tail.thirdLength. pose proof (Nat.Div0.mul_div_le (x-9) 4). apply Nat.div_le_lower_bound;lia. }
 assert (Tm:S (finalK k-x)*(Pnx P+3)=(S (finalK k)-S x)*(Pnx P+3)+(Pnx P+3)) by (replace (S (finalK k)-S x) with (finalK k-x) by lia;ring).
 rewrite Sl,Tm. split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q uu. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy W3;lia]|clear -Wy Yhi W3 R1;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q uu;clear -Up Wy W3 R1;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
Theorem gen_carry hh cb (src:Q*tape) : k mod 4=0 -> (64<=lin3e83_law.pK k)%Z -> 12<=C -> C+4<=lastTurn k -> lin3e695_law.rootFirst k C -> lin3f18_sweep.seedGap k ->
 lin3ya4_rear0.RearStop n hh cb -> Good k 0 -> kindOf k 0=Carry -> rU k 0+5<=rM k 0 -> lin3xw1_rows.Plain k 1 (2+z) -> kindOf k 1=Paid -> lin3xv6_cover.topDates k ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Proof.
 intros K4 Pk C12 Cq First Sg (Sz & TD & Law & Stop) G0 Cy Far G Pd Td Start Nx. pose proof k7c as K.
 pose proof (Stop _ _ (lin3ya4_car3.sweep_first k K Pk First Sg)) as Read. destruct (lin3ya4_car3.first_read k K C12) as (f & Bot).
 destruct (G 1 ltac:(lia)) as (G1 & _).
 assert (Rs:raisedOK k 1) by (apply (carry_raises k 0 K ltac:(lia));destruct G0 as (_ & F & _);rewrite Cy in F;exact F).
 pose proof (head_carry TD hh cb f (proj1 Sz) Read Bot Cq G0 Cy Far) as Head.
 pose proof (lin3ya4_car2.rows_S none none n z hh cb 22 Kz Z1 ltac:(lia) (lin3v23_low.low_floorR none none n z hh cb Kz (proj2 (proj2 Sz))) G Pd Rs (lin3xw1_rows.kid_top k z _ Kz Z1 G Td)) as Rw.
 assert (Ps:Pass n0 z (rowV k 1 false Paid::lin3xw1_rows.kidVs k 2 (S z))).
 { pose proof (lin3ya8_z_xu8_entry.pass_plain n0 z Kz Z1 (rowsK k 2 (S z)) (Z.of_nat (rU k 1)) Paid (rowsK_len _ _ _) (lin3xw1_rows.none_of k (S z) 2 (fun i I=>proj2 (G i ltac:(clear -I;lia)))) ltac:(discriminate)) as Q.
   rewrite <-(lin3xw1_rows.vs_is k (S z) 2 (fun i I=>proj2 (G i ltac:(clear -I;lia)))). apply Q. pose proof (facts_K k (2+z) 1 (fun i I=>proj1 (G i I))) as F. change (2+z) with (S (S z)) in F. rewrite rowsK_S,Pd in F. exact F. }
 pose proof (carry_cross TD _ Law First G0 Cy G1 Pd eq_refl) as Cr.
 destruct (lin3ya4_car0.slack_step _ _ _ n0 z _ hh _ cb _ _ _ _ _ _ src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) Cr Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End Carry.
