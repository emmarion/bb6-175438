(* lin3ya4_three3, by hand (stage lin3ya4): THE CHILD STEP WITH THE ROWS, THE ROOT WITH ROW TWO, AND THE STOP AS THREE ARGUMENTS, for a row three of any kind but Carry.
   HeadPart  : root and row two together: for ANY rear stop, the crossing (lin3ya4_gen.SiteG) and the child's head (childHeadX).
   part_any  : row two ordinary, any root lin3ya4_rt1.RootAny.   part_late : row two ordinary, the root that walks it once more.   part_lean, part_lean_late : row two leaning.
   RowsPart  : rows three and up are facts, none carries, the dates of the three top rows.   rows_any : they are lin3ya4_three1.RowsE 0, row three Spent or not.
   step_three : RearStop, HeadPart, RowsPart -> the machine's step.   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_z_w37_chain lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3ya8_z_xs4_kid lin3ya4_prop lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3e671_law lin3e714_train lin3e259_index.
From L3 Require lin3ya4_gen lin3ya4_rear0.
From L3 Require lin3e668_law lin3f27_fold lin3xu0_row lin3ya8_z_xu8_entry lin3ya6_parts lin3e653_start lin3e565_tail.
From L3 Require lin3xv4_state lin3xw1_rows lin3v23_low lin3xv6_cover.
From L3 Require Import lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state lin3xu0_arr lin3e223_place lin3xv6_kind lin3xv6_link lin3e35_kap lin3e27_geo.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation rootDate := lin3e671_law.rootDate.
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
From L3 Require lin3xt2_prod.
Local Notation rootG := lin3xt2_prod.rootG.
From L3 Require lin3ya4_cover4 lin3ya4_rt1 lin3ya4_rt3 lin3ya4_occ0 lin3ya4_again1 lin3ya4_car0 lin3ya4_cap0 lin3ya4_three1 lin3ya4_three2 lin3ya4_prod lin3ya8_z_xt3_two lin3xt3_two lin3e786_test lin3e786_switch lin3e786_fields lin3xw1_two lin3xv7_cover lin3x05_guard lin3ya1_gaps.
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
Definition HeadPart : Prop := forall hh cb,lin3ya4_rear0.RearStop n hh cb -> exists TD mg fr3,(22<=mg<=23)%Z /\ lin3ya4_gen.SiteG n TD /\ lin3xs6_z_w37_chain.childHeadX none none n TD hh (6*P+18) cb mg fr3.
Definition RowsPart : Prop := lin3xw1_rows.Plain k 1 (2+z) /\ lin3xv6_cover.topDates k.
(* ROW TWO ORDINARY *)
Theorem head_anyB u lo B f TD hh cb mg fr3 : lin3ya4_rt1.RootAny n0 u B f lo -> 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u (mk2 C) hh cb -> C+4<=lastTurn k ->
 lin3ya8_z_xt3_two.TwoRead n f mg fr3 -> lin3xs6_z_w37_chain.childHeadX none none n (lin3ya4_rt1.overTail k u B (lin3e786_switch.secondOut k C) TD) hh (6*P+18) cb mg fr3.
Proof.
 intros Ra C0 Pass Cq3 (R3 & Two). destruct Ra as (Ul & _ & _ & Bot). assert (Uc:u<=S C) by lia. pose proof k7t as K.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. set (q:=lastTurn k). intros U h a t g R Fb Td Pay.
 destruct (Pass _ h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold q in Run,Rw,Low,Up,I. set (ut:=lin3e705_end.turnsLeft (S n) hh) in *.
 pose proof (lin3v19_hbot.turns_small n hh) as U1. fold ut in U1. pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls. fold q in Cq3.
 assert (Tq:S (q-u)<=P0K k+1) by lia. assert (ES:S (q-C)*(P+3)=S (q-u)*(P+3)+lo) by (destruct Ul as [(-> & ->)|(-> & ->)];[lia|replace (S (q-C)) with (S (S (q-S C))) by lia;ring]).
 pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-u)*(P+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Y4:4*P+45<=y) by (clear -Low E4 EP F976 C0;lia).
 assert (Yhi:y+8*P+40<=limit P).
 { unfold lin3e714_train.limit. rewrite Nat.pow_2_r. pose proof (Nat.mul_le_mono_r _ _ (PK k+3) U1) as M1. pose proof (Nat.mul_le_mono_r _ _ (P+3) Tq) as M2. clear -Up M1 M2 EP EK C0. nia. }
 destruct (Bot (lin3e786_switch.secondOut k C U) y e ltac:(unfold Pnx;lia) Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2).
 destruct (Two U y2 e2 ltac:(clear -Wy Y4 Yhi;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3). unfold lin3xt3_two.twoGrow in W3. cbv zeta in W3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[exact R3|]. split;[exact M3|]. split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q ut. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy W3 ES;lia]|clear -Wy Yhi W3;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q ut;clear -Up Wy W3 ES Ul;lia|]. rewrite I,I2,D3. reflexivity.
Qed.
Theorem part_any u B f lo : lin3ya4_rt1.RootAny n0 u B f lo -> Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros Ra G Nc Far hh cb (Sz & TD & Law & Stop). pose proof k7t as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two). pose proof (lin3xw1_two.two_ok k K G Nc Far) as Ok.
 do 3 eexists. split;[exact Mg|]. split;[|exact (head_anyB u lo B f TD hh cb mg fr3 Ra (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq (Two f))].
 intros U c Bt. destruct (lin3e786_fields.to_root n U c K (proj1 (lin3e786_test.second_decides k K) Ok) Bt) as (root & R1 & At).
 destruct Ra as (_ & _ & RL & _). destruct (RL _ root (lin3ya6_parts.root_bare n0 _ root At)) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
 exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End].
Qed.
Theorem part_late : C mod 4=3 -> (15*A<=352*X)%Z -> Good k 0 -> kindOf k 0<>Carry -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros M H G Nc Far hh cb (Sz & TD & Law & Stop). pose proof k7t as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & C20 & Cq & _).
 destruct (lin3ya4_rt3.edge8 n0 z Kz M H) as (Cap & Y0 & Y3 & _ & Ro). pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia)) as X0.
 destruct (lin3ya4_cover4.late_kinds n0 z Kz Z1 K4 G Nc Far ltac:(clear -C20;lia) M ltac:(clear -H X0;lia)) as (mg & fr3 & Mg & Two). pose proof (lin3xw1_two.two_ok k K G Nc Far) as Ok.
 do 3 eexists. split;[exact Mg|]. split;[exact (lin3ya4_occ0.site_any (lin3ya4_occ0.edgeB k) _ (S C) n0 TD K Ok Ro Law)|].
 refine (lin3ya4_occ0.head_edge _ n z TD hh cb mg fr3 Kz (proj1 Sz) (Stop _ _ _) (lin3ya4_occ0.gap_read k K M Y0 Y3 H) C12 Cq Two).
 exact (lin3ya4_occ0.sweep_occ k K (lin3ya1_gaps.scale64 k K) (lin3xv7_cover.odd_three _ M) Cap).
Qed.
Theorem part_lean u B f lo : lin3ya4_rt1.RootAny n0 u B f lo -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros Ra Lf Far hh cb (Sz & TD & Law & Stop). destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 do 3 eexists. split;[|split;[exact (lin3ya4_rt1.lean_crossB n0 z Kz u lo B f Ra TD Law Lf)|exact (lin3ya4_rt1.head_leanB n0 z Kz Z1 u lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Lf Far)]]. lia.
Qed.
Theorem part_lean_late : C mod 4=3 -> (15*A<=352*X)%Z -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> HeadPart.
Proof.
 intros M H Lf Far hh cb (Sz & TD & Law & Stop).
 do 3 eexists. split;[|split;[exact (lin3ya4_again1.cross_lean n0 z Kz Z1 M H TD Law Lf)|exact (lin3ya4_again1.head_lean n0 z Kz Z1 M H TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M H)) Lf Far)]]. lia.
Qed.
(* THE ROWS, any kind of row three but Carry *)
Theorem rows_any hh cb mg fr3 : (22<=mg<=23)%Z -> lin3xs4_kid.sizes n hh cb -> RowsPart -> lin3ya4_three1.RowsE none none 0 n z hh cb mg fr3 lin3f27_link.F1 (lin3v22_cap.yhiOf n z) (lin3xw1_rows.kidVs k 1 (2+z)).
Proof.
 intros Mg Sz (G & Td). pose proof k7t as K. pose proof (lin3v23_low.low_floorR none none n z hh cb Kz (proj2 (proj2 Sz))) as Fl. pose proof (lin3xw1_rows.kid_top k z fr3 Kz Z1 G Td) as Fo.
 destruct (lin3xv6_cover.kind_dec (kindOf k 1) Spent) as [E|N]; [exact (lin3ya4_three2.rows_E none none n z hh cb mg fr3 Kz Z1 Mg Fl G E Fo)|].
 destruct (lin3xw1_rows.rows_G none none n z hh cb mg fr3 Kz Z1 Mg Fl G N Fo) as (Ex & R1 & R2 & R3 & R4).
 split;[exact (lin3ya4_cap0.cap_old n z Kz Ex)|]. split;[apply Nat.le_0_l|]. rewrite !Nat.sub_0_r,Nat.add_0_r. exact (conj R1 (conj R2 (conj R3 R4))).
Qed.
Theorem step_three : (exists hh cb,lin3ya4_rear0.RearStop n hh cb) -> HeadPart -> RowsPart -> forall src:Q*tape,
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Proof.
 intros (hh & cb & St) Hp Rp src Start Nx. destruct (Hp hh cb St) as (TD & mg & fr3 & Mg & Site & Head). destruct St as (Sz & _). pose proof (proj1 Rp) as G.
 assert (Ps:Pass n0 z (lin3xw1_rows.kidVs k 1 (2+z))).
 { rewrite <-(lin3xw1_rows.vs_is k (2+z) 1 (fun i I=>proj2 (G i I))). change (rowsK k 1 (2+z)) with ((Z.of_nat (rU k 1),kindOf k 1)::rowsK k 2 (S z)).
   apply lin3ya8_z_xu8_entry.pass_plain;[exact Kz|exact Z1|apply rowsK_len|apply lin3xw1_rows.none_of;intros i I;exact (proj2 (G i ltac:(lia)))|exact (proj2 (G 1 ltac:(lia)))|exact (facts_K k (2+z) 1 (fun i I=>proj1 (G i I)))]. }
 assert (Hs:lin3ya4_car0.HeadS none none 0 n TD hh (6*P+18) cb mg fr3).
 { intros U h a t g R Fb Td Pay. destruct (Head U h a t g R Fb Td Pay) as (e & y & o & l & R1 & R2 & R3 & (W1 & W2) & W3 & D). exists e,y,o,l.
   split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. rewrite Nat.sub_0_r,Nat.add_0_r. exact (conj (conj W1 W2) (conj W3 D)). }
 destruct (lin3ya4_three1.step_E _ _ 0 n0 z TD hh _ cb _ _ _ _ _ _ src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) (fun U c Bt=>Site _ c Bt) Hs (rows_any hh cb mg fr3 Mg Sz Rp) Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End Three.
