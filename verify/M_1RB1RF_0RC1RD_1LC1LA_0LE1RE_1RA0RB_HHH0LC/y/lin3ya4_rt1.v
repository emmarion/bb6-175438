(* lin3ya4_rt1 (stage lin3ya4): A LEANING ROW TWO UNDER ANY ROOT THAT HAS A LAW AND A READING OVER ANY BOTTOM, for every stop.
   RootAny    : a root as ONE argument (date, marker, body, exit front): lin3ya4_rear0.RootSweep, lin3ya6_parts.RootLawB, and a reading for any rear.
   gen_leanB  : lin3ya4_lean1.gen_lean with RootAny in place of the First root and its seed gap.   No level cap; no level, no step bound. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require lin3xs6_z_w37_chain lin3xs6_z_v23_chain lin3xs6_z_x32_frame lin3ya8_z_xs4_kid lin3ya4_prop lin3v19_hbot lin3f16_older lin3e38_lvl lin3f27_link lin3e705_end lin3f79_base lin3i22_rear lin3v05_end lin3e671_law lin3e714_train lin3e659_bound lin3e259_index lin3e716_iter.
From L3 Require lin3x48_gstop lin3ya4_gen lin3ya4_rear0.
From L3 Require lin3e668_law lin3e437_six lin3e554_source lin3f27_fold lin3xu0_row lin3ya8_z_xu8_entry lin3ya6_parts lin3e653_start lin3e565_tail.
From L3 Require lin3ya4_lean0 lin3xv4_two lin3xv4_state lin3xv4_link lin3w11_size lin3xw1_rows lin3v23_low lin3v06_coarse lin3v05_band lin3xv6_cover.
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
Local Notation leanTwo k := (lin3xv4_state.erowB k 0 false lin3xv4_state.Lean).
From L3 Require lin3xt2_prod lin3xs6_z_f27_link.
Local Notation rootG := lin3xt2_prod.rootG.
(* A ROOT OVER ANY BOTTOM: date u = C or C+1, row two's marker of date C, body B, exit front f; swept, with a law for ANY rear and a reading for ANY rear; at date C+1 the reading has one layer more *)
Definition readU (B:list run->list run) (f:lin3f27_link.front) k lo hi : Prop := let P:=upperP k in
 forall U y e,Pnx P+36<=y -> y+8*P+40<=limit P -> lin3xs6_z_f27_link.frontAt 19 P lin3f27_link.FE y e ->
 exists obj len e' y',lin3f79_base.StepOKL e obj len e' /\ lin3xs6_z_f27_link.frontAt 21 (Pnx P) f y' e' /\ y+lo<=y'<=y+hi /\ den (B U) 0inf=obj (den U 0inf).
Definition RootAny n0 u B f lo : Prop := let k:=level (S n0) in let C:=rootDate k in
 ((u=C /\ lo=0) \/ (u=S C /\ lo=upperP k+3)) /\ lin3ya4_rear0.RootSweep k u (mk2 C) /\
 lin3ya6_parts.RootLawB n0 (lin3xt2_prod.mkG u (mk2 C) B f) /\ readU B f k lo (4*upperP k+13).
Definition overTail k u (B:list run->list run) (F:list run->list run) (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop :=
 fun U => TD (lin3ya4_rear0.rearOf k u (mk2 (rootDate k)) (B (F U))).
Section Lean.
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
Lemma k7l : 7<=k. Proof. clear -Kz. lia. Qed.
Variables (u lo:nat) (B:list run->list run) (f:lin3f27_link.front).
Hypothesis Ra : RootAny n0 u B f lo.
Theorem lean_crossB TD : lin3ya4_rear0.RearLaw n TD -> lin3xv4_state.LeanF k 0 -> lin3ya4_gen.SiteG n (overTail k u B (leanTwo k) TD).
Proof.
 intros Law Lf U c Bt. pose proof k7l as K. destruct (lin3xv4_two.lean_two n0 U c K Lf Bt) as (root & R1 & At).
 destruct Ra as (_ & _ & RL & _). destruct (RL _ root At) as (edge & Go & Site).
 destruct (Law _ edge Site) as (dst & Run & End). exists dst. split;[exact (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 Go) Run)|exact End].
Qed.
Theorem head_leanB TD hh cb : 33<=cb<=4*PK k+9 -> lin3ya4_rear0.RearRead n TD u (mk2 C) hh cb -> C+4<=lastTurn k ->
 lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> lin3xs6_z_w37_chain.childHeadX none none n (overTail k u B (leanTwo k) TD) hh (6*P+18) cb 22 (lin3xv4_link.leanFront x).
Proof.
 intros C0 Pass Cq3 Lf Far. destruct Ra as (Ul & _ & _ & Bot). assert (Uc:u<=S C) by lia. pose proof k7l as K.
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
 destruct (Bot (leanTwo k U) y e Y4 Yhi Rw) as (o2 & l2 & e2 & y2 & Path & Mg21 & Wy & I2).
 assert (Mx:rM k 0=S (finalK k)) by reflexivity. assert (Xx:rU k 0=x) by reflexivity.
 assert (MP:finalK k+4<=P).
 { destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
   assert (C12:4*finalK k<=C) by (unfold lin3e668_law.finalCall;pose proof (Nat.div_mod_eq (C-12) 4) as Dv;lia). lia. }
 assert (E2:Pnx P=4*P+8) by (unfold Pnx;lia).
 assert (Dp:dP (rD k 0)=Pnx P) by reflexivity. assert (Jl:S (rU k 0)<rM k 0 /\ 0<lin3e659_bound.wideMarker (rD k 0) (rR k 0) (rM k 0-1)) by (clear -Lf;unfold lin3xv4_state.LeanF in Lf;cbv zeta in Lf;tauto). destruct Jl as (Jm & Last). rewrite Mx,Xx in Jm. rewrite Mx,Xx in Far.
 assert (Wm:lin3e659_bound.wideMarker (rD k 0) (rR k 0) (finalK k)<=finalK k/2) by apply lin3w11_size.wide_half.
 assert (Gr:lin3f27_link.rowGrow (rD k 0) (rR k 0) (rU k 0) (rM k 0)<=finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+10).
 { unfold lin3f27_link.rowGrow. rewrite Mx,Xx,Dp. replace (S (finalK k)-x) with (S (finalK k-x)) by lia. cbn [lin3e716_iter.savedCount]. replace (x+(finalK k-x)) with (finalK k) by lia. lia. }
 assert (Hi2:limit P+P+2+(finalK k/2+S (finalK k-x)*(Pnx P+3)+x/2+3*Pnx P+10)+3<=limit (Pnx P)).
 { pose proof (Nat.mul_le_mono_r (S (finalK k-x)) P (Pnx P+3) ltac:(lia)) as M2. pose proof (Nat.Div0.div_le_upper_bound (finalK k) 2 (finalK k) ltac:(lia)). pose proof (Nat.Div0.div_le_upper_bound x 2 x ltac:(lia)).
   unfold lin3e714_train.limit. rewrite !Nat.pow_2_r. rewrite E2 in *. clear -M2 MP F976 H H0 Jm. nia. }
 assert (T1:4*(Pnx P+3)<=(S (finalK k)-S x)*(Pnx P+3)) by (apply Nat.mul_le_mono_r;lia).
 destruct (lin3ya4_lean0.lean_read _ _ _ _ _ (lin3xv4_state.lean_date k 0 K ltac:(lia) (rM k 0) Lf (le_n _) Last) 21 f y2 e2 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(lia)
   ltac:(rewrite Dp,Mx,Xx;clear -Wy T1 Low E4 E2 F976 EP C0;unfold Pnx in *;lia) ltac:(rewrite Dp;clear -Hi2 Gr Wy Yhi;lia) Mg21) as (o3 & l3 & e3 & y3 & Run3 & M3 & W3 & D3). rewrite Dp in M3. rewrite Xx in M3.
 exists e3,y3,(fun zz:side=>obj (o2 (o3 zz))),(len+(l2+l3)).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Path Run3))|]. split;[unfold lin3xs6_z_f10_guard.rOK;lia|]. split;[exact M3|]. split.
 { unfold lin3xs6_z_v23_chain.low10R,lin3v19_hbot.baseH,lin3ya4_prop.none. cbv zeta. fold q ut. split;[apply Nat.max_lub;[clear;lia|clear -Low Wy W3 ES;lia]|clear -Wy Yhi W3 Gr;lia]. }
 split;[unfold lin3v19_hbot.baseH;cbv zeta;fold q ut;clear -Up Wy W3 Gr ES Ul;lia|]. rewrite I,I2. unfold lin3xv4_state.erowB,lim. rewrite D3. reflexivity.
Qed.
Theorem gen_leanB hh cb (src:Q*tape) : k mod 4=0 -> C+4<=lastTurn k ->
 lin3ya4_rear0.RearStop n hh cb -> lin3xv4_state.LeanF k 0 -> rU k 0+5<=rM k 0 -> lin3xw1_rows.Plain k 1 (2+z) -> kindOf k 1<>Spent -> lin3xv6_cover.topDates k ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src -> lin3ya8_z_xs4_kid.lineStep n z src.
Proof.
 intros K4 Cq (Sz & TD & Law & Stop) Lf Far G N3 Td Start Nx. pose proof k7l as K.
 pose proof (Stop _ _ (proj1 (proj2 Ra))) as Read.
 pose proof (head_leanB TD hh cb (proj1 Sz) Read Cq Lf Far) as Head.
 pose proof (lin3xw1_rows.rows_G none none n z hh cb 22 (lin3xv4_link.leanFront x) Kz Z1 ltac:(lia) (lin3v23_low.low_floorR none none n z hh cb Kz (proj2 (proj2 Sz))) G N3 (lin3xw1_rows.kid_top k z _ Kz Z1 G Td)) as Rw.
 assert (Ps:Pass n0 z (lin3xw1_rows.kidVs k 1 (2+z))).
 { rewrite <-(lin3xw1_rows.vs_is k (2+z) 1 (fun i I=>proj2 (G i I))). change (rowsK k 1 (2+z)) with ((Z.of_nat (rU k 1),kindOf k 1)::rowsK k 2 (S z)).
   apply lin3ya8_z_xu8_entry.pass_plain;[exact Kz|exact Z1|apply rowsK_len|apply lin3xw1_rows.none_of;intros i I;exact (proj2 (G i ltac:(lia)))|exact (proj2 (G 1 ltac:(lia)))|exact (facts_K k (2+z) 1 (fun i I=>proj1 (G i I)))]. }
 destruct (lin3ya4_gen.gen_step _ _ n0 z _ hh _ cb _ _ _ _ _ src Kz K4 Z1 (proj2 (proj1 Sz)) (le_n _) (proj2 Sz) (lean_crossB TD Law Lf) Head Rw Ps Start Nx) as (d & R & Ou & Hd).
 exists d. split;[exact R|]. unfold lin3xs6_z_x32_frame.lineEntry. do 5 eexists. split;[exact Ou|exact Hd].
Qed.
End Lean.
