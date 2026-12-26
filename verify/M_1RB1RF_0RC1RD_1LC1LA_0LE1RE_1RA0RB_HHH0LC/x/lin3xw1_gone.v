(* lin3xw1_gone (stage lin3xw1): row two read one call later (occupied root at date 3 mod 4), from FACTS of row two only.
   The statements and proofs are those of lin3ya4_two3 (child_second_free, child_second_goneS) with its two boolean tests of row two (bigT, cutT: interval tests, true only at tabled levels) replaced by the four integer facts they were used for (paidTwo).
   No level cap, no width, no test. *)
From L3 Require lin3e111_marg lin3e137_cnt lin3e221_loop lin3e584_row lin3e653_site lin3e671_law lin3e699_guard lin3e699_pin lin3e712_rest lin3e714_train lin3e716_iter lin3e726_cap lin3e93_sweep lin3f27_fold lin3h97_row.
From L3 Require lin3x92_cap lin3x92_scan lin3xf5_mark lin3e695_edge lin3e716_turn lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w12_rowg lin3xs6_z_f10_guard lin3f27_link lin3e566_law lin3e573_order lin3e653_start lin3e659_bound lin3e9_unit.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_lvl lin3e41_tow lin3e227_upper lin3e573_order lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e555_order.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e40_l3 lin3e437_six lin3e554_source lin3e653_start lin3e570_row.
From L3 Require Import lin3e41_tow.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e11_dom lin3e27_geo.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e39_inst lin3e227_upper lin3e786_switch lin3e83_law.
From L3 Require Import lin3e659_bound lin3e653_find.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e437_six lin3e554_source lin3e786_switch.
From L3 Require Import lin3e653_start.
Import ListNotations.
From L3 Require Import lin3e786_switch lin3e786_test.
From L3 Require Import lin3e570_row lin3e659_bound lin3e566_law lin3e40_w4 lin3e653_find lin3e653_start.
From L3 Require Import lin3e318_ratio lin3e555_order lin3e573_order lin3e653_find lin3e38_lvl lin3e40_w4 lin3e305_room lin3e309_factors lin3i23_rows lin3e566_law lin3w11_mass lin3w11_rows lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_pow lin3ya0_z_w48_pow.
From L3 Require lin3xi2_gone lin3w48_c_w16_occrow lin3e786_ready lin3h95_scale lin3e566_law lin3e566_law lin3v18_facew lin3x05_pass lin3x05_slot.
From L3 Require lin3exv_edge lin3exv_dates lin3x92_cap lin3x05_guard lin3w24_tight lin3xs6_z_w24_slot lin3f80_f26_generic lin3xs6_z_f80_f26_generic lin3xs6_z_xf5_read lin3w56_head lin3xs6_z_w56_head lin3w07_pair lin3w56_ends lin3e727_after lin3e726_paid lin3e726_lean lin3e695_line lin3e725_tag lin3f71_body lin3e716_turn lin3e717_paid lin3x05_slot lin3e668_law lin3e727_rewind lin3e725_space lin3v06_coarse lin3v05_band lin3f79_base lin3e729_caller.
From L3 Require Import lin3e223_place lin3e35_kap lin3e20_zone lin3e42_fast.
From L3 Require lin3ya0_width.
From L3 Require Import lin3xt1_two.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow wideMarker valueAt rowPrice tollL rowFund lin3e729_caller.returnFields lin3f27_link.rowGrow lin3f27_link.midLow lin3f27_link.rowFront lin3f27_link.botMg limitAt lin3e653_site.fourthAge.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation AP := lin3e9_unit.AP.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Open Scope nat_scope.
Definition paidTwo k : Prop := let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in
 2*(8*k+64)<=x /\ x<=finalK k /\ (tollL (dP d)<=rowPrice d r x)%Z /\ wideMarker d r x+2<=x/2 /\ 0<wideMarker d r (finalK k).
Theorem gone_facts k : 7<=k -> paidTwo k -> lin3exv_edge.spentMark (secondD k) (initialUpper k) (S (finalK k)) ->
 let d:=secondD k in let r:=initialUpper k in let u:=horizonX k in let h:=S (finalK k) in
 let P:=dP d in let zz:=lin3e716_iter.savedCount d r u (u/2) (h-u) in let x:=valueAt d r h 0 in
 u<h /\ lin3h97_row.rowOK d r u /\ lin3e725_tag.pricesFit d r h zz /\ 1<zz /\ wideMarker d r h=0 /\ (AP P<x)%Z /\ lin3e716_turn.digitOK d r h /\
 ((tollL P<=x)%Z -> forall y,y<=lin3e714_train.limit P -> lin3e717_paid.endBounds P y (Z.to_N (x-tollL P))).
Proof.
 intros K (Bg & J0 & Pd & Ma & Mb) G d r u h P zz x. assert (J:u<h) by (unfold u,h;clear -J0;lia).
 pose proof (row_second k K) as R. fold d r in R. replace (finalK k) with (h-1) in Mb by (unfold h;lia).
 destruct G as (Ov & C64 & A0 & A1). fold d r h in Ov,C64,A0,A1. destruct (lin3xi2_gone.ap_room k 0 d r K R) as (Ar & Au).
 assert (Z0:wideMarker d r h=0) by exact (lin3x92_cap.marker_gone d r h Ov).
 assert (Two:1<wideMarker d r (h-1)).
 { apply lin3xf5_mark.marker_two;[apply (Nat.div_le_lower_bound (h-1) 2 2);lia|lia|lia]. }
 destruct (lin3w48_c_w16_occrow.second_formG k h K Bg ltac:(fold u;unfold h in J;lia) J Pd Ma Mb) as (Ok & Gd & Pf & Sv). fold d r u in Ok,Gd,Pf,Sv.
 pose proof (lin3e653_start.computed_second k K) as Xc. fold u in Xc.
 pose proof (lin3e725_tag.plain_second k K) as Pl. fold d r in Pl.
 destruct (lin3e726_cap.second_ready k K) as [_ Rp]. fold d r in Rp.
 pose proof (proj1 (lin3h95_scale.second_lean d r k u K eq_refl (lin3e566_law.scale3_here k) (lin3e566_law.offset3_here k) Pl Rp Bg)) as Cl.
 pose proof (proj2 (lin3e786_ready.second_ready k u (h-1) K Xc ltac:(lia))) as Rd. replace (S (h-1)) with h in Rd by lia.
 destruct (Rd J) as (Vi & Li & _ & _ & _ & Mk).
 pose proof (proj2 (lin3e695_edge.first_iff d r u Vi Rp) Pd) as Fi.
 pose proof (lin3e695_edge.forced_fit d r u Rp Fi) as Fo.
 pose proof (lin3e716_turn.digits_from d r 1 u Vi Li Mk Fo h ltac:(lia)) as Dg.
 split;[exact J|]. split;[exact Ok|]. split;[exact Pf|]. split;[unfold zz;rewrite Sv;exact Two|]. split;[exact Z0|]. split;[exact Ov|]. split;[exact Dg|].
 intros Tl y Hy. refine (lin3x92_scan.zero_fee d r u h y Pl Cl ltac:(lia) ltac:(lia) Hy Z0 Tl _).
 assert (T0:(0<=tollL (dP d))%Z) by (pose proof (proj1 (proj2 (proj2 (proj2 Rp))));pose proof Rp as (_ & _ & _ & W0 & W1 & _);assert (0<4^Z.of_nat (dP d))%Z by (apply Z.pow_pos_nonneg;lia);lia).
 rewrite lin3e93_sweep.p4_eq. lia.
Qed.
Local Open Scope nat_scope.
Local Transparent lin3e668_law.finalCall lin3e223_place.upperP.
Theorem second_goneP n z :
 let k:=lin3e221_loop.level n in let v:=lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> lin3e671_law.rootDate k mod 4=3 -> 12<=lin3e671_law.rootDate k -> paidTwo k -> lin3exv_edge.spentMark (secondD k) (initialUpper k) (S (finalK k)) -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w56_head.childSecondX n (21+lin3f27_link.botMg v)%Z (lin3f27_link.botFront FE v).
Proof.
 intros k v Kz M3 C12 Two G (E5 & EFit).
 change (lin3e221_loop.level n) with k in E5,EFit.
 assert (K:7<=k) by lia.
 destruct (gone_facts k K Two G) as (J & Ok & Pf & Zz & Z0 & Ov & Dg & Fee).
 set (C0:=lin3e671_law.rootDate k) in *. set (C:=S C0).
 set (x:=horizonX k) in *. set (d:=secondD k) in *. set (r2:=initialUpper k) in *.
 set (m:=lin3e668_law.finalCall C).
 assert (Em:m=S (lin3e668_law.finalCall C0)) by exact (lin3x05_slot.final_next C0 C12 M3).
 set (F0:=lin3e668_law.finalCall C0) in *.
 set (T:=S (m-x)).
 destruct (lin3e668_law.final_bounds k C0 K (lin3e671_law.root_date k K)) as [XF0 _]. cbv zeta in XF0. fold x C0 F0 in XF0.
 assert (XF:x<=m) by lia.
 destruct (lin3v06_coarse.dates_digits n z Kz) as (_ & CH & _). cbv zeta in CH. fold k C0 in CH.
 destruct (lin3v05_band.top_facts k z Kz) as (HF & _). cbv zeta in HF.
 assert (Cm:4*m<=C).
 { unfold m,lin3e668_law.finalCall. pose proof (Nat.div_mod_eq (C-12) 4) as Dv.
   revert Dv. generalize ((C-12)/4),((C-12) mod 4). intros. lia. }
 set (P:=upperP k).
 assert (EP:P=8*P0K k+16) by (unfold P,lin3e223_place.upperP,Pnx,PK;lia).
 assert (MP:m<=P) by (unfold C in Cm;clear -Cm CH HF EP;lia).
 assert (H2:forall a,a/2<=a) by (intro a;apply Nat.Div0.div_le_upper_bound;lia).
 pose proof (H2 x) as X2'. pose proof (H2 m) as M2'.
assert (T5:5<=T) by (unfold T;lia).
 destruct (lin3f71_body.body_rooms P T (x/2) (m/2) T5 ltac:(unfold T;clear -XF MP Cm CH HF EP;lia) ltac:(clear -XF MP X2';lia) ltac:(clear -MP M2';lia)) as (A & B & E).
 pose proof (lin3w56_ends.two_ends_at k C0 K XF0 EFit) as Gd2.
 set (t:=S F0-x).
 assert (Gd:lin3f80_f26_generic.row_guards d r2 x (x/2) t).
 { unfold lin3e727_after.twoGuards,lin3e727_rewind.second_guards,lin3e725_space.secondTurns in Gd2. cbv zeta in Gd2. fold d r2 x in Gd2. fold F0 in Gd2.
   replace (S (F0-x)) with t in Gd2 by (unfold t;lia). exact Gd2. }
 set (zz:=lin3e716_iter.savedCount d r2 x (x/2) t) in *.
 assert (Zb:zz<=F0).
 { destruct t as [|a] eqn:Et;[unfold t in Et;lia|].
   destruct (Gd a ltac:(lia)) as (_ & Hz & (Kp & _) & _). cbv zeta in Hz,Kp.
   unfold zz. cbn [lin3e716_iter.savedCount]. assert (x+a=F0) by (unfold t in Et;lia). lia. }
 pose proof Ok as (_ & Lu & _ & Mid0 & Lean0).
 pose proof (lin3w24_tight.second_slot k K) as Sl. fold d r2 x in Sl. fold v in Sl.
 pose proof (proj1 (regPL k 1 ltac:(lia))) as F976. change (976<=P) in F976.
 assert (P8:128<=Pnx P) by (unfold Pnx;lia).
 unfold lin3xs6_z_w56_head.childSecondX. cbv zeta. fold k C0 C P d r2 x m v. fold T.
 split;[pose proof (lin3f27_fold.botMg_bound v);unfold lin3xs6_z_f10_guard.rOK;lia|].
 intros q s Q M.
 assert (D48:Pnx P=4*P+8) by (unfold Pnx;lia).
 change (Pnx P) with (dP d) in *.
 assert (TM:5*(dP d+3)<=T*(dP d+3)) by (apply Nat.mul_le_mono_r;lia).
 assert (Eh:S F0=x+t) by (unfold t;lia).
 destruct (lin3xs6_z_xf5_read.gone_zeroL d r2 x 21 false (S F0) zz q 3 s ltac:(lia) P8 Lu Mid0 Lean0 ltac:(lia) Z0 Zz Pf Dg
   ltac:(lia) ltac:(lia) Ov (fun Tl=>Fee Tl (q+dP d+1) ltac:(lia)) M) as (o1 & l1 & e1 & Run1 & M1 & D1).
 cbn [Nat.add] in M1. replace (q+dP d+3+zz+0) with (q+dP d+3+zz) in M1 by lia.
 destruct (lin3xs6_z_f80_f26_generic.row_rewind_c d r2 x P8 (lin3e695_line.second_lined k K)
   (fun u y=>lin3e726_paid.second_paid_end k u y K) (fun u y K'=>lin3e726_paid.second_lean_middle k u y K' K) (fun u y=>lin3e726_lean.second_lean_end k u y K)
   21 x (x/2) t ltac:(lia) (le_n x) Gd false (q+dP d+3+zz) e1 ltac:(lia) ltac:(fold zz;unfold T in E;lia) M1) as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
 fold zz in Y.
 assert (Tt:T=S t) by (unfold T,t;lia).
 destruct t as [|a] eqn:Et0;[unfold t in Et0;lia|]. cbv iota in M2.
 destruct (lin3xs6_z_w24_slot.slot_from_E 21 (dP d) v y e2 ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) ltac:(unfold lin3xs6_z_f10_guard.rOK;lia) P8 Sl
   ltac:(rewrite Tt in B;lia) ltac:(rewrite Tt in E;lia) M2) as (o3 & l3 & e3 & q3 & Run3 & M3' & W3 & D3).
 exists (fun w=>o1 (o2 (o3 w))),(l1+(l2+l3)),e3,q3.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run2 Run3))|].
 split;[exact M3'|]. split;[rewrite Tt;lia|].
 intro Tr. rewrite Tt,rear_succ,<-Eh. fold zz. rewrite D1,D2,D3. reflexivity.
Qed.
Lemma over_mark d r u : LvD d -> (0<=lin3e573_order.capital d r)%Z -> wideMarker d r u+2<=u/2 -> (AP (dP d)<valueAt d r u (u/2-2))%Z.
Proof.
 intros D B H. pose proof (lin3w11_rows.half_le u) as U.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (Lw & E0 & _). change (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) with (wideMarker d r u) in Lw,E0. destruct E0 as [E|E];[lia|].
 apply Z.leb_gt in E. pose proof (lin3e573_order.mark_order d r u (wideMarker d r u) u (u/2-2) D B ltac:(lia) ltac:(lia) (le_n _) ltac:(lia)) as O. lia.
Qed.
Theorem second_later n z :
 let k:=lin3e221_loop.level n in let v:=lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k) in
 k=z+7 -> lin3e671_law.rootDate k mod 4=3 -> 20<=lin3e671_law.rootDate k -> paidTwo k -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z -> lin3w07_pair.secondEnds0 n ->
 lin3xs6_z_w56_head.childSecondX n (21+lin3f27_link.botMg v)%Z (lin3f27_link.botFront FE v).
Proof.
 intros k v Kz M3 C20 Two X4 SE. assert (K:7<=k) by lia.
 destruct (lin3exv_dates.two_total k K M3 C20 X4) as [Sv|Sp].
 - apply (lin3xs6_z_w56_head.child_second_anyX n z Kz).
   destruct SE as (E5 & (E1 & E2 & _)). change (lin3e221_loop.level n) with k in E5,E1,E2.
   assert (Em:lin3e668_law.finalCall (S (lin3e671_law.rootDate k))=S (finalK k)) by exact (lin3x05_slot.final_next (lin3e671_law.rootDate k) ltac:(lia) M3).
   unfold lin3w56_head.secondEndsX. cbv zeta. change (lin3e221_loop.level n) with k. rewrite Em.
   split;[lia|]. split;[exact E1|]. split;[exact E2|].
   destruct (Z_le_gt_dec (valueAt (secondD k) (initialUpper k) (S (finalK k)) 0) (AP (dP (secondD k)))) as [Le|Gt];[rewrite Em;exact Le|].
   pose proof (lin3x92_cap.marker_gone _ _ _ (Z.gt_lt _ _ Gt)) as Z0. lia.
 - assert (C12:12<=lin3e671_law.rootDate k) by lia. exact (second_goneP n z Kz M3 C12 Two Sp SE).
Qed.
End WidthS.
