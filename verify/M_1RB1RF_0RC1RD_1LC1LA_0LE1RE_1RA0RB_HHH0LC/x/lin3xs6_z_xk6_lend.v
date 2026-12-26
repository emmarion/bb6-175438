(* lin3xs6_z_xk6_lend: lin3xk6_lend WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xk6_lend. *)
From L3 Require lin3xk6_link lin3xs6_z_xk6_link.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e267_class lin3e288_reserve lin3e34_tr lin3e41_fin lin3e41_tow lin3e514_deficit lin3e51_wakef lin3e525_tick lin3e572_start lin3e626_kind lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e739_pay lin3e756_step lin3e769_width lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h100_zone lin3xs6_z_h100_zone lin3h15_e504_hist lin3h32_line lin3h36_four lin3h40_route lin3h42_rect lin3h48_s7 lin3h51_adm lin3h58_exit lin3h81_after lin3h92_meter lin3i08_kind lin3i22_rear lin3i42_end lin3i42_link lin3xs6_z_i42_link lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_loose lin3xs6_z_v11_loose lin3v11_zone lin3xs6_z_v11_zone lin3v13_link lin3xs6_z_v13_link lin3v17_lend lin3xs6_z_v17_lend lin3x03_root lin3x07_lend lin3xs6_z_x07_lend lin3x07_site lin3xs6_z_x07_site lin3xb7_link lin3xs6_z_xb7_link.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e51_wakef lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e41_fin lin3e288_reserve lin3e525_tick.
From L3 Require Import lin3h36_four lin3h42_rect lin3h48_s7 lin3h51_adm lin3h40_route lin3h58_exit.
From L3 Require Import lin3xk6_lend.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation ka9 := (level 5).
Local Notation up9 := (lin3e514_deficit.upstairs (level 5)).
Local Notation d9 := (lin3e41_fin.d3K (level 5) 0 0 0).
Local Notation d5 := (lin3e267_class.d5K (level 5) 0 0 0).
Local Notation e6 := (towerD (level 5) 3 0 0 0).
Local Notation e7 := (towerD (level 5) 4 0 0 0).
Local Notation P4 := (Pnx up9).
Local Notation P5 := (Pnx (Pnx up9)).
Local Notation P6 := (Pnx (Pnx (Pnx up9))).
Local Notation P7 := (Pnx (Pnx (Pnx (Pnx up9)))).
Local Notation e3 := (e4 (level 5) 0).
Local Notation lv := lin3e34_tr.lvOf.
Local Notation readyGap := lin3e525_tick.readyGap.
Local Notation rich := lin3e288_reserve.rich.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation firstL := lin3h48_s7.firstL.
Local Notation KVk := lin3e93_sweep.KV.
Local Notation KEk := lin3e93_sweep.KE.
Local Notation K1k := lin3e93_sweep.K1.
Local Notation carriesR := lin3h40_route.carriesR.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation w8 := (towerD (level 5) 5 0 0 0).
Local Open Scope nat_scope.
Local Notation farT := lin3h81_after.farT.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Open Scope nat_scope.
Local Notation line_kind_next := lin3xs6_z_v17_lend.line_kind_next.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation marker_half := lin3x07_lend.marker_half.
Section LineEnd.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields) (mm:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation root := (d0,r0,CR,mm,rootRow).
Local Notation atRefusal := (lin3x03_root.atRefusalV n CR rootRow).
Local Notation frontV := (lin3xs6_z_x07_lend.frontV rootRow).
Local Notation winV := (lin3xs6_z_x07_lend.winV n CR rootRow mm).
Variable fl : lin3i42_link.gfront.
Variables (dm:lin3f27_fold.rowD) (B0:list run->list run).
Definition guardsLN (fr:lin3f27_link.front) (qe:nat) (wz0:list lin3f27_fold.rowD) (lo hi:nat) : Prop :=
 let wz:=dm::wz0 in CR<mm /\ fr<>FV /\ lo+2*length wz+1<=qe<=hi /\
 lin3xs6_z_v13_link.rowGuardV 9 d0 r0 CR mR mm rootRow (fr,3) (lo+2*length wz+1) hi /\
 lin3xs6_z_xk6_link.linkL 10 (Pnx up) frontV fl lo (hi+lin3f27_link.rowGrow d0 r0 CR mm) wz (fun T=>B0 (rowsRuns wz0 T)) /\
 0<lin3xs6_z_x07_site.countV n CR mm.
Lemma guard_prefix fr qe wz lo hi : guardsLN fr qe wz lo hi -> lin3xs6_z_x07_site.prefixV n CR mm qe.
Proof.
 intros (Cm & _ & Win & G & _ & Pos). destruct G as (_ & _ & _ & _ & _ & Pf & _ & _ & _ & Lo & Hi).
 change (dP d0) with up in Lo,Hi.
 assert (Sg:lin3xs6_z_x07_site.countV n CR mm<=lin3f27_link.rowGrow d0 r0 CR mm).
 { unfold lin3xs6_z_x07_site.countV,lin3f27_link.rowGrow. remember (mm-CR) as t eqn:E. destruct t as [|t];[exfalso;clear - E Cm;lia|].
   cbn [lin3e716_iter.savedCount]. generalize (S t*(dP d0+3)). intro. clear. lia. }
 split;[exact Pos|]. split;[exact Pf|].
 assert (Pu:25<=Pnx up) by (unfold upperP,Pnx;clear;lia).
 revert Pu Lo Hi Sg Win. generalize (lin3xs6_z_x07_site.countV n CR mm),(lin3f27_link.rowGrow d0 r0 CR mm),(lin3e714_train.limit up),(Pnx up).
 clear. intros. lia.
Qed.
Theorem line_rowsN (M:N->Z) fr qe (FbN:N) ws l P0 z (R:list run) (c:Q*tape) lo hi :
 let wz0:=ws++lin3i42_end.tieRows l z in let wz:=dm::wz0 in
 lin3xs6_z_x07_site.lineStopV n CR rootRow M mm fr qe ->
 atRefusal FbN [] (B0 (rowsRuns ws (runsZ P0 z R))) c ->
 lin3i42_end.presentAll P0 l z ->
 guardsLN fr qe wz0 lo hi ->
 exists (dst:Q*tape) q',c -[tm]->+ dst /\ winV qe wz q' /\
  lin3xs6_z_i44_tape.atGM (M FbN) (S n) (10+Z.of_nat (length wz)) (lin3f27_fold.liftP (length wz) (Pnx up))
    fl q'
    (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) z) R) dst.
Proof.
 intros wz0 wz Pass H Pz Gd. pose proof (guard_prefix _ _ _ _ _ Gd) as Px.
 destruct Gd as (Cm & Nf & Win & G & Rest & Pos).
 assert (H2:atRefusal FbN [] (B0 (rowsRuns wz0 (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) z) R))) c).
 { unfold wz0. rewrite lin3i42_end.runs_app,<-(lin3i42_end.tie_runs l P0 z R Pz). exact H. }
 destruct (Pass Px FbN [] _ c H2) as (mid & Run1 & At).
 destruct (lin3xs6_z_xk6_link.met_front_rowsN fl (M FbN) (S n) fr qe d0 r0 CR mR mm rootRow wz (fun T=>B0 (rowsRuns wz0 T)) lo hi _ mid
   eq_refl Cm (marker_half CR) Nf G Rest Win At) as (dst & q' & Run2 & Wq & Wq' & Vq & En).
 exists dst,q'. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run2)|].
 split;[exact (conj Wq (conj Wq' Vq))|exact En].
Qed.
Theorem line_endN (M:N->Z) fr qe (FbN:N) ws l P0 z (R:list run) (c:Q*tape) lo hi
  (T:nat) gs y g u bb s p (j:Z) i (B:lin3e756_step.sizes) :
 let wz0:=ws++lin3i42_end.tieRows l z in let wz:=dm::wz0 in let C:=Pnx T in let r:=(10+Z.of_nat (length wz))%Z in
 4<=n -> (r<=r)%Z ->
 lin3xs6_z_x07_site.lineStopV n CR rootRow M mm fr qe ->
 atRefusal FbN [] (B0 (rowsRuns ws (runsZ P0 z R))) c ->
 lin3i42_end.presentAll P0 l z ->
 guardsLN fr qe wz0 lo hi ->
 lin3f27_fold.liftP (length wz) (Pnx up)=T -> lin3f27_fold.liftP (length l) P0=T ->
 fl=(F1,bb) ->
 skipn (length l) z=(gs++[lin3e525_tick.sixGap T],Some y,Some g)::lin3e572_start.singleton C u ->
 128<=T -> Forall (lin3h100_zone.between T T) gs -> lin3h100_zone.between T (2*T+6) y -> (lin3e105_skel.rN y=1 \/ lin3e105_skel.rN y=3) ->
 lin3e51_wakef.bchk (2*T+3) g=true -> lin3h100_zone.between T (Pnx T) (g-lin3e51_wakef.bneed (2*T+3)) -> lin3e105_skel.rN (g-lin3e51_wakef.bneed (2*T+3))=3 ->
 lin3e739_pay.looseBand C (Z.to_N (u-lin3e227_upper.tollL C)) ->
 lin3e626_kind.suffix s p=den R 0inf -> lin3i22_rear.iceExp (S n) j ->
 (forall q',winV qe wz q' ->
   64<=q' /\ Z.to_nat (r-536870912)+(T+40)<=q'+length gs /\ q'+length gs+3*T+12<=lin3e714_train.limit T /\
   lin3xs6_z_v11_loose.looseRoomG (r+2) C (q'+length gs+3*T+9) /\
   match s with
   | lin3e626_kind.FrozenV => lin3i22_rear.iceArithG (S n) j i false (PEof C) (q'+length gs+3*T+9+C+3) p
   | _ => lin3i08_kind.endKind n i false B R (PEof C) (q'+length gs+3*T+9+C+3)
   end) ->
 (M FbN<=p4 (lin3e769_width.upperLimit (level (S n)) i false-7))%Z ->
 c0 -[tm]->+ c ->
 exists dst,c -[tm]->+ dst /\ lin3i22_rear.nextAt n i false B dst.
Proof.
 intros wz0 wz C r N4 Rr Pass H Pz Gd ET ET2 EF Etop L128 Gs Yb Yr Chk Wb Wr LB Sf JE Sz Cap Start.
 destruct (line_rowsN M fr qe FbN ws l P0 z R c lo hi Pass H Pz Gd) as (mid & q' & Run1 & Win & At).
 cbv zeta in At,Win. fold wz0 in At,Win. fold wz in At,Win. rewrite ET,ET2,EF,Etop in At.
 destruct (Sz q' Win) as (Q & Q2 & U & Room & EA).
 assert (R0:lin3xs6_z_f10_guard.rOK r) by (unfold lin3xs6_z_f10_guard.rOK,r;lia).
 assert (R2:lin3xs6_z_f10_guard.rOK (r+2)) by (unfold lin3xs6_z_f10_guard.rOK,r in *;lia).
 destruct (lin3xs6_z_v11_zone.met_top_rearG (M FbN) (S n) r T gs y g u R mid q' bb R0 R2 L128 Gs Yb Yr Chk Wb Wr Q Q2 U Room LB At)
   as (mid2 & Run2 & Rear).
 cbv zeta in Rear. fold C in Rear.
 destruct (line_kind_next (r+2+1) n j i B s p R (PEof C) _ _ (M FbN) mid2 ltac:(unfold r in *;lia) N4 JE Sf EA Cap
   (progress_evstep_trans _ _ _ _ (progress_trans _ _ _ _ Start Run1) Run2) Rear) as (dst & Run3 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Run1 Run2) Run3)|exact Nx].
Qed.
End LineEnd.
