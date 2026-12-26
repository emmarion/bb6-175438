(* lin3xs6_z_x07_lend: lin3x07_lend WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x07_lend. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e223_place lin3e227_upper lin3e257_budget lin3e257_measured lin3e259_index lin3e41_tow lin3e51_wakef lin3e525_tick lin3e572_start lin3e626_kind lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e739_pay lin3e756_step lin3e769_width lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h100_zone lin3xs6_z_h100_zone lin3h15_e504_hist lin3h58_exit lin3i08_kind lin3i22_rear lin3i42_end lin3i42_link lin3xs6_z_i42_link lin3i42_low lin3i44_tape lin3xs6_z_i44_tape lin3r_rules lin3v11_loose lin3xs6_z_v11_loose lin3v11_tierows lin3xs6_z_v11_tierows lin3v11_zone lin3xs6_z_v11_zone lin3v13_link lin3xs6_z_v13_link lin3v17_lend lin3xs6_z_v17_lend lin3x03_root lin3x07_site lin3xs6_z_x07_site.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e51_wakef lin3f10_guard lin3xs6_z_f10_guard lin3e221_loop lin3e93_sweep lin3e223_place lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e525_tick.
From L3 Require Import lin3h58_exit.
From L3 Require Import lin3x07_lend.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation line_kind_next := lin3xs6_z_v17_lend.line_kind_next.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Section LineEnd.
Variables (n:nat) (CR:nat) (rootRow:lin3e257_budget.fields) (mm:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation mR := (markerAt 2 CR).
Local Notation root := (d0,r0,CR,mm,rootRow).
Local Notation atRefusal := (lin3x03_root.atRefusalV n CR rootRow).
Definition frontV : lin3i42_link.gfront := lin3i42_link.botG (FE,3) rootRow.
Definition winV (qe:nat) (wz:list lin3f27_fold.rowD) (q':nat) : Prop :=
 qe<=q'+2*length wz+1 /\ q'<=qe+lin3f27_fold.rowsGrow (root::wz) /\
 qe+lin3i42_low.rowsLowG (root::wz)<=q'+2*length wz+1.
Definition guardsLV (fr:lin3f27_link.front) (qe:nat) (wz:list lin3f27_fold.rowD) (lo hi:nat) : Prop :=
 CR<mm /\ fr<>FV /\ lo+2*length wz+1<=qe<=hi /\
 lin3xs6_z_v13_link.rowGuardV 9 d0 r0 CR mR mm rootRow (fr,3) (lo+2*length wz+1) hi /\
 lin3xs6_z_v11_tierows.rowsOKG2 10 (Pnx up) frontV lo (hi+lin3f27_link.rowGrow d0 r0 CR mm) wz /\
 0<lin3xs6_z_x07_site.countV n CR mm.
Lemma guard_prefix fr qe wz lo hi : guardsLV fr qe wz lo hi -> lin3xs6_z_x07_site.prefixV n CR mm qe.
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
Theorem line_rowsV (M:N->Z) fr qe (FbN:N) ws l P0 z (R:list run) (c:Q*tape) lo hi :
 let wz:=ws++lin3i42_end.tieRows l z in
 lin3xs6_z_x07_site.lineStopV n CR rootRow M mm fr qe ->
 atRefusal FbN ws (runsZ P0 z R) c ->
 lin3i42_end.presentAll P0 l z ->
 guardsLV fr qe wz lo hi ->
 exists (dst:Q*tape) q',c -[tm]->+ dst /\ winV qe wz q' /\
  lin3xs6_z_i44_tape.atGM (M FbN) (S n) (10+Z.of_nat (length wz)) (lin3f27_fold.liftP (length wz) (Pnx up))
    (lin3v11_tierows.rowsFrontG2 frontV wz) q'
    (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) z) R) dst.
Proof.
 intros wz Pass H Pz Gd. pose proof (guard_prefix _ _ _ _ _ Gd) as Px.
 destruct Gd as (Cm & Nf & Win & G & Rest & Pos).
 assert (H2:atRefusal FbN wz (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) z) R) c).
 { destruct H as (T & post & Fr & In & Wd). exists T,post. split;[exact Fr|]. split;[exact In|].
   rewrite Wd,(lin3i42_end.tie_runs l P0 z R Pz). unfold wz. rewrite lin3i42_end.runs_app. reflexivity. }
 destruct (Pass Px FbN wz _ c H2) as (mid & Run1 & At).
 destruct (lin3xs6_z_v13_link.met_front_rowsV2 (M FbN) (S n) fr qe d0 r0 CR mR mm rootRow wz lo hi _ mid
   eq_refl Cm (marker_half CR) Nf G Rest Win At) as (dst & q' & Run2 & Wq & Wq' & Vq & En).
 exists dst,q'. split;[exact (progress_evstep_trans _ _ _ _ Run1 Run2)|].
 split;[exact (conj Wq (conj Wq' Vq))|exact En].
Qed.
Theorem line_endV (M:N->Z) fr qe (FbN:N) ws l P0 z (R:list run) (c:Q*tape) lo hi
  (T:nat) gs y g u bb s p (j:Z) i (B:lin3e756_step.sizes) :
 let wz:=ws++lin3i42_end.tieRows l z in let C:=Pnx T in let r:=(10+Z.of_nat (length wz))%Z in
 4<=n -> (r<=r)%Z ->
 lin3xs6_z_x07_site.lineStopV n CR rootRow M mm fr qe ->
 atRefusal FbN ws (runsZ P0 z R) c ->
 lin3i42_end.presentAll P0 l z ->
 guardsLV fr qe wz lo hi ->
 lin3f27_fold.liftP (length wz) (Pnx up)=T -> lin3f27_fold.liftP (length l) P0=T ->
 lin3v11_tierows.rowsFrontG2 frontV wz=(F1,bb) ->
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
 intros wz C r N4 Rr Pass H Pz Gd ET ET2 EF Etop L128 Gs Yb Yr Chk Wb Wr LB Sf JE Sz Cap Start.
 destruct (line_rowsV M fr qe FbN ws l P0 z R c lo hi Pass H Pz Gd) as (mid & q' & Run1 & Win & At).
 fold wz in At. rewrite ET,ET2,EF,Etop in At.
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
