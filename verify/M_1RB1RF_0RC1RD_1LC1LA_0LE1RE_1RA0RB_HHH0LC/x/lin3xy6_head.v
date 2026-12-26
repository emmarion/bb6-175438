(* lin3xy6_head, by hand (stage lin3xy6): STOP, ROOT AND ROW TWO OF THE CHILD AS ONE ARGUMENT, for every kind of row two.
   head_plain : row two ordinary: lin3xy6_prod.HeadAt at EVERY root (the roots of lin3ya4_cover8.lowRoot8 through lin3ya4_prop.RootKid and lin3xx5_cover.kid_cover11, the others through lin3ya4_three3.HeadPart).
   head_lean  : row two leaning (lin3ya4_cover8.head_eight), or lowRoot8.
   head_law   : row two unpaid at an even date with a law (lin3xy6_rows.GoodK, a Law state), under every root lin3ya4_rt1.RootAny and under the root that walks it once more; or lowRoot8.
   head_carry : row two carrying, the rows above it any map: lin3xy6_prod.HeadCarry; or lowRoot8.
   No level cap; no level, no step bound. *)
From L3 Require lin3xy6_prod lin3xy6_rows lin3xy6_raise lin3xy6_walk lin3xy6_law lin3xy6_step lin3xx7_state lin3xx7_law lin3ya4_cover7 lin3ya4_cover8 lin3ya4_three3 lin3ya4_again1 lin3ya4_rt2 lin3ya4_prop lin3ya4_genp lin3xw1_two lin3xy1_near lin3xx5_cover lin3xs4_kid lin3e696_last lin3e696_law lin3e695_law lin3f18_sweep lin3e729_inner lin3f34_rows.
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3ya8_z_xs4_kid lin3ya4_prop lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3e786_test lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3e671_law lin3e714_train lin3e259_index.
From L3 Require lin3ya4_rear0.
From L3 Require lin3e668_law lin3e437_six lin3e554_source lin3e766_view lin3f27_fold lin3f34_rows lin3i48_shape lin3i49_final lin3xi2_visit lin3xi2_spent lin3xu0_row lin3xu0_walk lin3ya8_z_xu8_entry lin3ya6_parts lin3e572_depth lin3e572_real lin3e653_start lin3e565_tail.
From L3 Require lin3ya4_car0 lin3ya4_car2 lin3xw1_rows lin3v23_low lin3v06_coarse lin3v05_band lin3xv6_cover.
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
From L3 Require lin3ya4_rt3 lin3ya4_occ0 lin3ya4_again0 lin3ya6_three lin3ya6_lean lin3ya6_gone lin3xv4_state lin3xv4_two lin3xv4_link lin3x05_guard lin3x05_slot lin3xi2_seed lin3xs4_stop lin3ya4_gen lin3xv7_cover lin3ya1_gaps lin3ya4_prod lin3xs6_z_f10_guard lin3xs6_z_f27_link lin3xs6_z_f17_row lin3xv7_slot lin3xe3_root lin3e707_cost lin3x11_debris lin3xs6_z_f23_read lin3xs6_z_e714_step lin3e123_tg lin3xu3_core lin3e136_foldv lin3e131_foldw lin3xs6_z_i06_rear lin3ya8_z_xt2_prod lin3xt2_prod lin3xs4_roots lin3xs4_product lin3xv5_cover lin3e93_sweep lin3x48_gstop.
From L3 Require Import lin3xx7_state lin3xv4_state.
Local Notation GoodK := lin3xy6_rows.GoodK.
Local Notation lowRoot8 := lin3ya4_cover8.lowRoot8.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation HeadAt := lin3xy6_prod.HeadAt.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Section Head.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation x := (horizonX k).
Local Notation d2 := (lin3e437_six.secondD k).
Local Notation r2 := (lin3e554_source.initialUpper k).
Local Notation P := (upperP k).
Local Notation FE := lin3f27_link.FE.
Hypothesis Kz : k=z+7.
Hypothesis Z2 : 2<=z.
Let Z1 : 1<=z := Nat.le_trans _ _ _ (Nat.le_succ_diag_r 1) Z2.
Hypothesis K4 : k mod 4=0.
Lemma k7h : 7<=k. Proof. clear -Kz. lia. Qed.
Lemma far2 : rU k 0+5<=rM k 0.
Proof. exact (lin3xy1_near.two_far k ltac:(clear -Kz Z2;lia)). Qed.
(* a stop for every rear, and root and row two *)
Theorem from_part : lin3ya4_three3.HeadPart n0 -> HeadAt n0.
Proof.
 intro H. destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & St). destruct (H hh cb St) as (TD & mg & fr & Mg & Site & Hd). destruct St as (Sz & _).
 do 8 eexists. split;[exact Mg|]. split;[exact Sz|]. split;[|split;[exact Site|exact Hd]]. apply le_n.
Qed.
(* the older arguments: lin3ya4_genp.gen_level's three cases *)
Theorem from_kid fi la lb mg fr : (22<=mg<=23)%Z -> lin3e786_test.secondOK k=true -> lin3ya4_prop.HeadK n fi la lb mg fr -> HeadAt n0.
Proof.
 intros Mg Ok Hd. pose proof k7h as K. destruct (lin3xx5_cover.kid_cover11 n z Kz K4 (lin3ya1_gaps.scale64 k K)) as (hh & cb & St).
 destruct (lin3ya4_prop.stop_all n fi hh cb St) as (S1 & S2 & S3).
 assert (Fin:forall TD rc,lin3xs4_kid.sizes n hh cb -> rc<=6*P+18 -> lin3ya4_gen.SiteG n TD -> lin3xs6_z_w37_chain.childHeadX la lb n TD hh rc cb mg fr -> HeadAt n0).
 { intros TD rc Sz Rc Site H. do 8 eexists. exact (conj Mg (conj Sz (conj Rc (conj Site H)))). }
 destruct Hd as [(RC & Sg & H)|[(Od & Ca & Og & En & H)|(Fb & Fi & H)]].
 - destruct (S1 RC Sg) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). refine (Fin TD rc Sz _ (lin3ya4_gen.site_plain n TD K Ok RC Law) H'). clear -Rc. lia.
 - destruct (S2 Od Ca Og) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). exact (Fin TD rc Sz Rc (lin3ya4_gen.site_occ n TD K Ok En Law) H').
 - destruct (S3 Fb Fi) as (Sz & TD & Law & Stop). destruct (H TD hh cb Sz Stop) as (rc & Rc & H'). refine (Fin TD rc Sz _ (lin3ya4_gen.site_plain n TD K Ok (or_introl Fi) Law) H'). clear -Rc. lia.
Qed.
Theorem head_plain : Good k 0 -> kindOf k 0<>Carry -> HeadAt n0.
Proof.
 intros G Nc. pose proof k7h as K. pose proof far2 as Far. destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[(M & H)|T]].
 - exact (from_part (lin3ya4_three3.part_any n0 z Kz Z1 K4 u B f lo Ra G Nc Far)).
 - exact (from_part (lin3ya4_three3.part_late n0 z Kz Z1 K4 M H G Nc Far)).
 - destruct (lin3ya4_prod.sizes_k n z Kz) as (C12 & C20 & Cq & Big). pose proof (lin3xw1_two.two_ok k K G Nc Far) as S2. destruct (lin3xw1_two.two_kid n z Kz G Nc Far) as (mg & fr3 & Mg & Two).
   assert (Fin:forall fi,(exists fr,lin3ya4_prop.RootKid n fi fr) -> HeadAt n0) by (intros fi (fr & Ro);exact (from_kid fi _ _ mg fr3 Mg S2 (lin3ya4_prop.head_split n z fi fr mg fr3 Kz Ro (Two fr)))).
   destruct T as [(F & _)|(NF & T)];[exact (Fin true (lin3ya4_prop.root_first n K C12 Cq F))|]. destruct T as [T|(Ev & XA)].
   + assert (Fl:lin3e696_last.rootFull k C) by (unfold lin3e696_last.rootFull;cbv zeta;rewrite lin3i08_join.root_scale;exact T).
     apply (Fin false). apply (lin3ya4_prop.root_extra n false K C12 Cq NF Fl).
     destruct (lin3ya4_prop.mod4 C) as [M|[M|[M|M]]];[exfalso|left;exact M|exfalso|right;exact M].
     all:apply NF;left;unfold lin3e696_last.rootFull in Fl;cbv zeta in Fl;rewrite (lin3xw1_cover.even_marker n0 z) in Fl;[exact Fl|exact Kz|exact Z1|].
     all:pose proof (Nat.div_mod_eq C 4) as D4;rewrite M in D4;symmetry.
     * apply (Nat.mod_unique C 2 (2*(C/4)) 0);[clear;lia|clear -D4;lia].
     * apply (Nat.mod_unique C 2 (2*(C/4)+1) 0);[clear;lia|clear -D4;lia].
   + apply (Fin false). apply (lin3ya4_prop.root_void n false K C12 Cq (conj Ev XA)). clear -Ev. pose proof (Nat.div_mod_eq C 4). pose proof (Nat.div_mod_eq C 2). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). lia.
Qed.
Theorem head_lean : lin3ya6_lcover.GoodE k 0 -> lin3ya6_lcover.leans k 0 -> HeadAt n0 \/ lowRoot8 k.
Proof. intros G L. destruct (lin3ya4_cover8.head_eight n0 z Kz Z2 K4 G (or_introl L)) as [H|H];[left;exact (from_part H)|right;exact H]. Qed.
(* ROW TWO WITH A LAW *)
Section Law.
Variables (Sl:list run->list run) (f0:lin3f27_link.front).
Definition lawTwo : list run->list run := lin3xx7_law.lawRow k 0 (rM k 0) Sl.
Section Any.
Variables (u lo:nat) (B:list run->list run) (f:lin3f27_link.front).
Hypothesis Ra : lin3ya4_rt1.RootAny n0 u B f lo.
Theorem law_crossB TD : lin3ya4_rear0.RearLaw n TD -> lin3xx7_law.LawF k 0 Sl f0 -> lin3ya4_gen.SiteG n (lin3ya4_rt1.overTail k u B lawTwo TD).
Proof.
 intros Law Lf U c Bt. pose proof k7h as K. destruct (lin3xx7_state.two_law n0 Sl f0 U c K Lf Bt) as (root & R1 & At).
 destruct Ra as (_ & _ & RL & _). destruct (RL _ root At) as (edge & Go & Site).
 destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End].
Qed.
Theorem head_lawB TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u (mk2 C) hh cb -> C+4<=lastTurn k ->
 GoodK k 0 (Law Sl f0) -> rU k 0+5<=rM k 0 -> lin3xs6_z_w37_chain.childHeadX none none n (lin3ya4_rt1.overTail k u B lawTwo TD) hh (6*P+18) cb 22 f0.
Proof.
 intros C0 Pass Cq3 Lf Far. destruct Lf as (_ & Er & Rd0). destruct Ra as (Ul & _ & _ & Bot). assert (Uc:u<=S C) by lia. pose proof k7h as K.
 unfold lin3xs6_z_w37_chain.childHeadX. cbv zeta. set (q:=lastTurn k). intros U h a t g R Fb Td Pay.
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
 destruct (Bot (lawTwo U) y e Y4 Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2).
 assert (Mx:rM k 0=S (finalK k)) by reflexivity. assert (Xx:rU k 0=x) by reflexivity.
 assert (MP:finalK k+4<=P).
 { destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
   assert (C12:4*finalK k<=C) by (unfold lin3e668_law.finalCall;pose proof (Nat.div_mod_eq (C-12) 4) as Dv;lia). lia. }
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 assert (Dp:dP (rD k 0)=Pnx P) by reflexivity. assert (Jl:S (rU k 0)<rM k 0 /\ 0<lin3e659_bound.wideMarker (rD k 0) (rR k 0) (rM k 0-1)) by (clear -Er;unfold lin3xu0_walk.evenRow in Er;tauto). destruct Jl as (Jm & Last). rewrite Mx,Xx in Jm. rewrite Mx,Xx in Far.
 assert (Wm:lin3e659_bound.wideMarker (rD k 0) (rR k 0) (finalK k)<=finalK k/2) by apply lin3w11_size.wide_half.
 assert (Gr:lin3f27_link.rowGrow (rD k 0) (rR k 0) (rU k 0) (rM k 0)<=finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+10).
 { unfold lin3f27_link.rowGrow. rewrite Mx,Xx,Dp. replace (S (finalK k)-x) with (S (finalK k-x)) by lia. cbn [lin3e716_iter.savedCount]. replace (x+(finalK k-x)) with (finalK k) by lia. lia. }
 assert (Hi2:limit P+P+2+(finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+10)+3<=limit (Pnx P)).
 { pose proof (Nat.mul_le_mono_r (S (finalK k-x)) P (Pnx P+3) ltac:(lia)) as M2. pose proof (Nat.Div0.div_le_upper_bound (finalK k) 2 (finalK k) ltac:(lia)). pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)).
   unfold lin3e714_train.limit. rewrite !Nat.pow_2_r. rewrite E2 in *. clear -M2 MP F976 H H0 Jm. nia. }
 assert (T1:4*(Pnx P+3)<=(S (finalK k)-S x)*(Pnx P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (Rd0 21%Z ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)) as (gr & Gr0 & Sr).
 assert (Fits:y2+lin3f27_link.rowGrow (rD k 0) (rR k 0) (rU k 0) (rM k 0)+4<=limit (Pnx P)) by (clear -Hi2 Gr Wy Yhi F976;lia).
 destruct (lin3xy6_walk.law_link k 0 K ltac:(lia) Sl f0 gr 21%Z f y2 y2 Er Gr0 Sr ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(clear -Wy Y4 F976;unfold Pnx in Y4;lia) ltac:(rewrite Dp,Mx,Xx;change (Z.to_nat (21-536870912)) with 0;clear -Wy T1 Y4 E2 F976;change (Pnx (Pnx P)) with (4*Pnx P+8);lia) ltac:(rewrite Dp;exact Fits) y2 e2 (conj (le_n _) (le_n _)) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3). rewrite Dp in M3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[exact M3|]. split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q ut. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy W3 ES;lia]|clear -Wy Yhi W3 Gr;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q ut;clear -Up Wy W3 Gr ES Ul;lia|]. rewrite I,I2. unfold lawTwo. rewrite D3. reflexivity.
Qed.
Theorem part_law : GoodK k 0 (Law Sl f0) -> lin3ya4_three3.HeadPart n0.
Proof.
 intros Gk hh cb (Sz & TD & Law & Stop). destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 do 3 eexists. split;[|split;[exact (law_crossB TD Law (proj1 (proj2 (proj1 Gk))))|exact (head_lawB TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Gk far2)]]. lia.
Qed.
End Any.
Section Late.
Hypothesis M3 : C mod 4=3.
Hypothesis Hl : (15*(12*Z.of_nat P+16+4*lin3x05_guard.contact k)<=352*4^Z.of_nat P)%Z.
Theorem read_law : GoodK k 0 (Law Sl f0) -> exists gr,gr<=4*Pnx P+13 /\ lin3ya4_again1.ReadTwo n0 (lin3xx7_law.lawRow k 0 (S (rM k 0)) Sl) ((rM k 0-rU k 0)*(Pnx P+3)+x/2+gr) f0.
Proof.
 intros (_ & Er & Rd). pose proof k7h as K. pose proof far2 as Far. assert (Dp:dP (rD k 0)=Pnx P) by reflexivity.
 destruct (Rd 21%Z ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia)) as (gr & Gr & Sr). exists gr. split;[rewrite Dp in Gr;exact Gr|].
 intros U y e Y Yhi Fr. pose proof (lin3ya4_again1.room_two n0 z Kz Z1 M3 y (4*Pnx P+13) Yhi ltac:(lia)) as Rm. pose proof (Nat.mul_le_mono_r 5 (rM k 0-rU k 0) (Pnx P+3) ltac:(lia)) as T5.
 destruct (lin3ya4_again1.final_fit n0 z Kz Z1 M3) as (_ & F976). assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 destruct (lin3xy6_raise.even_raised k 0 K ltac:(lia) 21 y e Sl f0 gr _ Er Gr (le_n _) Sr (lin3ya4_again1.raised_here n0 z Kz Z1 M3 Hl) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp;change (Z.to_nat (21-536870912)) with 0;change (Pnx (Pnx P)) with (4*Pnx P+8);clear -T5 Y;lia) ltac:(rewrite Dp;lia) Fr) as (o & l & e' & y' & Run & Mg & W1 & W2 & D).
 rewrite Dp in Mg,W1,W2. do 2 eexists. exists e',y'. split;[exact Run|]. split;[exact Mg|]. split;[change (rU k 0) with x in *;clear -W1 W2 T5 E2;lia|exact (D U)].
Qed.
Theorem part_law_late : GoodK k 0 (Law Sl f0) -> lin3ya4_three3.HeadPart n0.
Proof.
 intros Gk hh cb (Sz & TD & Law & Stop). pose proof k7h as K. destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _). pose proof (proj1 (proj2 (proj1 Gk))) as Lf. pose proof far2 as Far.
 destruct (read_law Gk) as (gr & Gr & Rt).
 do 3 eexists. split;[|split].
 2:{ intros U c Bt. destruct (lin3xx7_state.two_law n0 Sl f0 U c K Lf Bt) as (root & R1 & At).
     destruct (lin3ya4_again1.root_again n0 z Kz M3 Hl _ _ root (lin3xx7_state.law_again n0 Sl f0 U K Lf) At) as (edge & Go & Site).
     destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End]. }
 2:{ exact (lin3ya4_again1.head_none n0 _ _ _ _ _ _ (lin3ya4_again1.head_again n0 z Kz Z1 M3 Hl _ _ _ 0 TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M3 Hl)) Cq Rt
     ltac:(change (rM k 0) with (S (lin3e668_law.finalCall (rootDate k))) in *;change (rU k 0) with x in *;replace (S (lin3e668_law.finalCall (rootDate k))-x) with (S (lin3e668_law.finalCall (rootDate k)-x)) by lia;clear -Gr;unfold Pnx in *;lia))). }
 lia.
Qed.
End Late.
Theorem head_law : GoodK k 0 (Law Sl f0) -> HeadAt n0 \/ lowRoot8 k.
Proof.
 intro G. destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[(M & H)|T]];[left|left|right;exact T];apply from_part.
 - exact (part_law u lo B f Ra G).
 - exact (part_law_late M H G).
Qed.
End Law.
(* ROW TWO CARRYING *)
Theorem carry_two A mid : Fact k 0 Carry -> Fact k 1 Paid -> lin3e729_inner.beforeTwo n (rowsRuns [rowV k 1 false Paid] A) mid ->
 exists m1,mid -[tm]->+ m1 /\ lin3xi2_seed.atRootB n (rowsRuns [rowV k 0 false Carry] (rowsRuns [rowV k 1 true Paid] A)) m1.
Proof.
 intros F2 (Yh & Pd) Bt. pose proof k7h as K.
 cbn [Fact] in F2. cbv zeta in F2. destruct F2 as (O & M4 & C5 & Ch). change (lin3xu0_walk.evenRow d2 r2 x (S (finalK k))) in O. destruct O as (Ev & _ & X12 & _ & Toll & _). change (rU k 0) with x in M4.
 pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
 change (horizonY k<thirdLength x) in Yh.
 assert (Ce:forall m,lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) m) by (intro m;right;rewrite (lin3i49_final.third_base k K);exact Pd).
 assert (Row:forall b,rowsRuns [rowV k 1 b Paid] A=
   lin3e766_view.retryRow (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (if b then S (thirdLength x) else thirdLength x) A).
 { intro b. rewrite (lin3i48_shape.retry_row _ _ _ _ A (Ce _)),(lin3i49_final.third_base k K). destruct b;reflexivity. }
 rewrite (Row false) in Bt.
 assert (X3:(3<=4^Z.of_nat (dP d2))%Z) by (change 3%Z with (Z.pred (4^1))%Z;assert (4^1<=4^Z.of_nat (dP d2))%Z by (apply Z.pow_le_mono_r;[lia|unfold lin3e437_six.secondD;cbn;unfold Pnx;lia]);lia).
 destruct (lin3xi2_visit.two_arrival n C A mid K (lin3e671_law.root_date k K) (lin3xi2_spent.date40 _ M4 X12) ltac:(change (2*rowPrice d2 r2 x<=11*4^Z.of_nat (dP d2))%Z in C5;clear - C5 X3;lia) Tp Toll Yh Bt) as ((m1 & Run1 & Ar) & Re).
 assert (Ex:lin3xi2_visit.extraTwo k (S (finalK k)) A=rowsRuns [rowV k 0 false Carry] (rowsRuns [rowV k 1 true Paid] A)).
 { rewrite (Row true). unfold lin3xi2_visit.extraTwo. cbv zeta.
   rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ M4)). reflexivity. }
 rewrite Ex in Ar,Re.
 exists m1. split;[exact Run1|exact (conj Ar (conj Re Logic.I))].
Qed.
Section Carry.
Variable sts : nat->xstate.
Hypothesis Cl : lin3xy6_prod.CleanK n0 z sts.
Local Notation ups := (xrowsB k 2 false (lin3xx7_grow.rowsX k sts 2 (S z))).
Lemma ups_is b : sts 1=Old (Reg Paid) -> forall X,xrowsB k 1 b (lin3xx7_grow.rowsX k sts 1 (2+z)) X=rowsRuns [rowV k 1 b Paid] (ups X).
Proof. intros E X. change (2+z) with (S (S z)). rewrite lin3xx7_grow.rowsX_S,E. reflexivity. Qed.
Theorem head_carry : xCarry (sts 0)=true -> lin3xy6_prod.HeadCarry n0 z sts \/ lowRoot8 k.
Proof.
 intro Cy. pose proof k7h as K. pose proof far2 as Far. pose proof Cl as (G & _ & A & _). pose proof (A 0 ltac:(lia) Cy) as P1. pose proof (carry_is _ Cy) as E0.
 pose proof (G 0 ltac:(lia)) as (G0 & _). pose proof (G 1 ltac:(lia)) as (G1 & _).
 pose proof (lin3xx7_cover.factX k 0 _ G0) as F0. rewrite E0 in F0. pose proof (lin3xx7_cover.factX k 1 _ G1) as F1'. rewrite P1 in F1'. cbn [xFact eFact] in F0,F1'.
 assert (Gd:Good k 0 /\ kindOf k 0=Carry).
 { rewrite E0 in G0. destruct G0 as (_ & Es & (_ & Gg & _)). destruct (lin3ya6_lcover.leans_dec k 0) as [L|L];[rewrite (lin3ya6_lcover.kindE_lean k 0 L) in Es;discriminate Es|]. rewrite (lin3ya6_lcover.kindE_reg k 0 L) in Es. injection Es as Es. split;[exact (Gg L)|symmetry;exact Es]. }
 destruct Gd as (Gd & Kc). destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 destruct (lin3ya4_cover8.root_kinds8 n0 z Kz Z2 K4) as [(u & B & f & lo & Ra)|[(M & H)|T]];[left|left|right;exact T];destruct (lin3ya4_cover8.rear_all n0 z Kz K4) as (hh & cb & (Sz & TD & Law & Stop));exists hh,cb.
 - exists (lin3ya4_rt1.overTail k u B (rowsRuns [rowV k 0 false Carry]) TD),22%Z. split;[lia|]. split;[exact Sz|]. split.
   + intros X0 mid Bt. rewrite (ups_is false P1) in Bt. destruct (carry_two _ mid F0 F1' Bt) as (m1 & Run1 & At). rewrite <-(ups_is true P1 X0) in At.
     destruct Ra as (_ & _ & RL & _). destruct (RL _ m1 At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
     exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
   + exact (lin3ya4_rt2.head_carryB n0 z Kz Z1 u lo B f Ra TD hh cb (proj1 Sz) (Stop _ _ (proj1 (proj2 Ra))) Cq Gd Kc Far).
 - exists (lin3ya4_again1.lateTail n0 (rowsRuns [rowV k 0 true Carry]) TD),22%Z. split;[lia|]. split;[exact Sz|]. split.
   + intros X0 mid Bt. rewrite (ups_is false P1) in Bt. destruct (carry_two _ mid F0 F1' Bt) as (m1 & Run1 & At). rewrite <-(ups_is true P1 X0) in At.
     destruct (lin3ya4_again1.root_again n0 z Kz M H _ _ m1 (lin3ya6_lean.carry_again n0 z Kz _ M F0) At) as (edge & Go & Site). destruct (Law _ edge Site) as (dst & Run & End).
     exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ Run1 Go) Run)|exact End].
   + assert (Sl:lin3ya4_car2.slack k=4*Pnx P+11+rM k 1) by (unfold lin3ya4_car2.slack;change (dP (rD k 1)) with (Pnx (Pnx P));unfold Pnx;lia).
     assert (R1:rM k 1<=finalK k/2).
     { change (rM k 1) with (lin3e565_tail.thirdLength x). unfold lin3e565_tail.thirdLength. change (rM k 0) with (S (finalK k)) in Far. change (rU k 0) with x in Far. pose proof (Nat.Div0.mul_div_le (x-9) 4). apply Nat.div_le_lower_bound;lia. }
     exact (lin3ya4_again1.head_again n0 z Kz Z1 M H _ _ _ (lin3ya4_car2.slack k) TD hh cb (proj1 Sz) (Stop _ _ (lin3ya4_again1.sweep_here n0 z Kz M H)) Cq (lin3ya4_again1.read_carry n0 z Kz Z1 M H Gd Kc Far)
      ltac:(rewrite Sl;change (rM k 0) with (S (finalK k)) in *;change (rU k 0) with x in *;replace (S (finalK k)-x) with (S (finalK k-x)) by lia;clear -R1;unfold Pnx;lia)).
Qed.
End Carry.
End Head.
