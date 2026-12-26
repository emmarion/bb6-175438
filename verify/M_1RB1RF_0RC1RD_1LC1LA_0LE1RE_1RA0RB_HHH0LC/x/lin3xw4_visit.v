From BusyCoq Require Individual62 TM.
From L3 Require lin3e669_align lin3e8_arith lin3e9_inv lin3xu2_row lin3xu2_inst lin3xu2_core lin3xu2_seed lin3e776_enough lin3e15_cross lin3e15_ucls lin3e40_lvg lin3e316_wide lin3e11_inv lin3e34_tr lin3e672_budget lin3e664_solid lin3xv4_visit lin3xw4_res lin3e766_view lin3e565_seed lin3e565_tail lin3e766_lean lin3xe3_num lin3xt2_walk lin3exi_walk lin3e20_zone lin3e227_upper lin3e257_budget lin3e323_base lin3e41_tow lin3e551_read lin3e570_row lin3e594_prefix lin3e647_price lin3e666_tail lin3e674_clock lin3e695_edge lin3e716_iter lin3e729_row lin3e729_slots lin3e766_growth lin3e766_turn lin3e766_roll lin3r_rules lin3e767_fund lin3e768_prior.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e666_tail lin3e674_clock.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e34_tr lin3e732_parent.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge lin3e257_budget lin3e647_price lin3e729_slots lin3e729_row lin3e729_caller lin3e716_iter.
Import ListNotations.
From L3 Require Import lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place lin3e766_growth lin3e766_turn lin3e766_roll.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xw4_visit (stage lin3xw4, CLASS A, the band AP .. 26/3 X at EVEN dates): A ROW VISITED DEEP: the climber passes the slot marker, lands at size P - 1 and falls into the fee.  Any row, no level.
   deepRow back  : the row at its last date m; back P x g R is what the visit makes of the slot (six gap, fee g) over R
   deep_turn / deep_visit : any shape `back` that is a walk (deepWalk), so one proof for both shapes:
     strip S i  : highBack P i  (form index i a variable: (512 - 160/4^(i+1)) X < 15 A <= (512 - 40/4^(i+1)) X)
     whole train: leanBack P i  (15 A > 512 X and the train falls whole after i drops: fellAll)
   The visit asks x >= toll P - toll (P-1) + 9 P + 102, that is x >= 8 X + 9 P + 99.  Below that (AP = 8 X - 3 P - 12 up) the landing at size P - 1 does not exist: `sliver`. *)
Local Opaque rowPrice.
Local Notation highBack := lin3xu2_row.highBack.
Local Notation leanBack := lin3xu2_row.leanBack.
Local Notation highScan := lin3xu2_row.highScan.
Local Notation enoughSlot := lin3e776_enough.enoughSlot.
Definition deepSlot (back:nat->Z->N->list run->list run) (d:ldat) (x:Z) (v:fields) (T:list run) : list run := let P:=dP d in let '(_,_,a,b):=v in
 match a with Some g => back P x g (runsB P b T) | None => [] end.
Definition deepRow back (d:ldat) r u m T : list run := afterPasses d r (S u) (u/2) m (deepSlot back d (rowPrice d r u) (returnFields d r u) T).
Definition landing P (x:Z) : Prop := (AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1))%Z.
Local Transparent valueAt.
Section Scan.
Variables (d:ldat) (r:Z) (u:nat).
Local Notation P := (dP d).
Local Notation h := (u/2).
Local Notation x := (valueAt d r u h).
Hypothesis V : viable d r.
Hypothesis Rap : rapid d.
Hypothesis Long : durable d r u.
Hypothesis Line : linedUp d.
Hypothesis Dig : markedFrom d r u.
Hypothesis Old : intact d r u h.
Hypothesis U1 : 1<=u.
Hypothesis Hw : dh d<=P-1.
Hypothesis Ld : landing P x.
Lemma half : h<=u. Proof. pose proof (Nat.Div0.mul_div_le u 2). lia. Qed.
Lemma mark_half : wideMarker d r u=h.
Proof.
 destruct (lin3e664_prefix.usable d r u V) as (M & _). destruct (lt_dec (wideMarker d r u) h) as [J|J];[|lia].
 pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as W. destruct Ld as ((_ & B) & _). change (tollL P<=x)%Z in W. lia.
Qed.
Lemma now_bounds i : i<h -> (dlo d<=valueAt d r u i<=AP P)%Z.
Proof. destruct (lin3e664_prefix.usable d r u V) as (_ & _ & B). rewrite mark_half in B. exact (B i). Qed.
Lemma new_intact : intact d r (S u) h.
Proof. destruct (lin3e664_prefix.usable d r u V) as (_ & N & _). rewrite mark_half in N. exact N. Qed.
Theorem row_scan : let rs:=saved d r u h in let a:=rowIn d r u in
 highScan d a rs /\ lin3e525_tick.lastPaid P a rs=x /\ removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h.
Proof.
 intros rs a. pose proof V as (D & Rg & Cap & Low). pose proof half as Hu. pose proof (proj1 Rg) as Big. pose proof D as (_ & _ & _ & LO & _ & Gap0 & _).
 destruct (solid_record d r u h D Old Hu) as [Last Rest]. fold a in Last,Rest.
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,ledger,tagged. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
   split;[exact (lin3e669_align.floor_value d r (u-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (u-1) i u i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) (proj2 (now_bounds i ltac:(lia)))). }
 assert (Gap:forall v,(dlo d<=v<=AP P)%Z -> (4100<=KR P+4-3*v)%Z).
 { intros v Hv. pose proof (lin3e38_sz.KR_R P Rg) as K1. pose proof (lin3e38_sz.AP_R P Rg) as A1. pose proof (lin3e38_sz.L_A P Rg) as L1. pose proof (lin3e38_sz.A_big P Rg) as B1. pose proof (lin3e38_sz.n_A P Rg) as N1. lia. }
 assert (E:List.map lin3e9_inv.gz (passGaps d r u h)=List.map (lin3e8_arith.gOut (KR P)) rs).
 { unfold passGaps,lin3e11_inv.gapsOf. fold rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold lin3e9_inv.gz,lin3e8_arith.gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:lin3e34_tr.newL P a rs=lin3e8_arith.trR (KR P) a (List.map lin3e9_inv.gz (passGaps d r u h))) by (rewrite E;reflexivity).
 assert (LP:lin3e525_tick.lastPaid P a rs=x) by (unfold lin3e525_tick.lastPaid;rewrite NL,lin3e8_arith.trR_last;exact Last).
 assert (RL:removelast (lin3e34_tr.newL P a rs)=saved d r (S u) h).
 { rewrite NL,Rest. unfold saved,ledger,tagged. replace (S u-1) with u by lia. reflexivity. }
 split;[|exact (conj LP RL)].
 destruct Ld as (Pr & Lo & Hi). pose proof (proj1 (lin3e672_budget.two_landings P Rg)) as AP0. pose proof (proj1 Line) as W.
 pose proof W as (_ & _ & Ud & _). pose proof (lin3e695_drop.digit_bound d W) as Ub. pose proof (N2Z.is_nonneg (lin3e15_ucls.ub (dcl d))) as Ub0.
 pose proof (lin3xu2_inst.high_land d x W ltac:(lia) Hw (Dig u h (le_n _) (le_n _))) as Land. cbv zeta in Land.
 assert (Rz:lin3e15_cross.RangeZG (dcl d) (P-1) (x-tollL P+tollL (P-1))).
 { split.
   - unfold lin3e15_ucls.RloG. lia.
   - pose proof (lin3e38_sz.AP_R P Rg) as A0. pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as A1. pose proof (lin3e17_law.LpN_Z (P-1)) as L1. lia. }
 specialize (Land Rz).
 unfold highScan,lin3xu2_row.highScan. rewrite LP. split;[exact D|]. split;[exact Rg|]. split;[exact Gap|]. split;[exact B|]. split;[|split;[lia|exact Land]].
 rewrite RL. unfold saved,ledger,tagged. replace (S u-1) with u by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (now_bounds i ltac:(lia)) as N0. split;[exact N0|]. exact (Long u i (le_n _) ltac:(lia) N0).
Qed.
(* the shape is a walk of the row at this date *)
Definition deepWalk (back:nat->Z->N->list run->list run) : Prop := forall g R,enoughSlot P g ->
 walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,None)] R [(passGaps d r (S u) h,None,None)] (back P x g R).
Hypothesis H2 : (2<=dh d).
Theorem strip_walk i : dh d+S i<P -> lin3xu2_seed.windowed P (dh d) x -> lin3xu2_core.onStrip P (S i) x -> deepWalk (fun P=>highBack P i).
Proof.
 intros J W On g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.high_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W On Fee).
Qed.
Theorem train_walk i : dh d+S i<P -> lin3xu2_seed.windowed P (dh d) x -> (512*lin3e774_residue.scale P<15*lin3e772_index.chargeAt P x)%Z ->
 (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH P i x in lin3xu2_core.fellAll q T) -> deepWalk (fun P=>leanBack P i).
Proof.
 intros J W Hi Fell g R Fee. destruct row_scan as (S0 & LP & RL). pose proof (lin3xu2_row.lean_row d (rowIn d r u) (saved d r u h) g R i S0 H2 J) as G. cbv zeta in G. rewrite LP,RL in G. exact (G W Hi Fell).
Qed.
Theorem deep_turn back j g b T : deepWalk back -> enoughSlot P g ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[sixGap P],Some g,b)] T w Y /\ kept d r (S u) h Y w (deepSlot back d x (j,sixGap P,Some g,b) T).
Proof.
 intros W Fee. exists [(passGaps d r (S u) h,@None N,@None N)],(back P x g (runsB P b T)). split;[exact (W g (runsB P b T) Fee)|]. split;[exact new_intact|reflexivity].
Qed.
End Scan.
Definition slotEnough P (v:fields) : Prop := let '(_,_,a,_):=v in match a with Some g => enoughSlot P g | None => False end.
Lemma even_slot d r u : 9<=u -> u mod 2=0 -> exists j g b,returnFields d r u=(j,sixGap (dP d),Some g,b).
Proof.
 intros U9 E. destruct (lin3e565_tail.third_tail u U9) as (T1 & T2).
 assert (Pu:u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) \/ u=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)+3).
 { pose proof (Nat.div_mod_eq u 2) as Du. unfold lin3e565_seed.thirdDate in *. lia. }
 destruct Pu as [Pu|Pu];[rewrite (lin3e767_fund.phase_one d r u Pu)|rewrite (lin3e768_prior.phase_three d r u Pu)];do 3 eexists;reflexivity.
Qed.
Theorem deep_visit back A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A -> u<m -> readyRow d r i u m ->
 (dM d<x)%Z -> dh d<=P-1 -> landing P x -> u mod 2=0 -> 9<=u -> deepWalk d r u back -> slotEnough P (returnFields d r u) ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (deepRow back d r u m R) m [] dst.
Proof.
 intros P x Flex Walk U Ready Lo Hw Ld Ev U9 Wk Fee Start (Pres & View & Tail).
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View,Tail in Old. fold P in Old. change (runsZ (Pnx P) [] R) with R in Old.
 unfold deepRow. fold x. destruct (even_slot d r u U9 Ev) as (j & g & b & F). rewrite F in Old,Fee|-*. cbn [slotEnough] in Fee.
 destruct (deep_turn d r u V Rap ltac:(lia) Hw Ld back j g b R Wk Fee) as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[sixGap P],Some g,b)] R).
 { unfold P at 1. rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig Lo) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u) Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
