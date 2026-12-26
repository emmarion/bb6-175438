(* lin3xu2_root (part law, shape B of lin3exu Q41): THE CASCADE AT THE ROOT, OFF THE LINE.  Any level n (pinch, fold and child: one proof, the root is the same frame lowD k 3), any ODD root date,
   any strip j a variable.  Same conclusion form as lin3exk_root.root_short and lin3exi_root.root_leanU (rootAtB).
   root_cascade  contact x <= AP (inside the slot marker), strip j;  root_high  AP < x, strip S i;  root_lean  AP < x, 15A > 512 X: falls as a whole train (joins root_leanU at 520 X). *)
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3exk_root lin3e38_win lin3xu2_seed lin3xu2_core lin3xu2_row lin3xu2_inst lin3e108_end lin3e675_drop lin3e679_cfz lin3e672_budget lin3e594_pass lin3e93_sweep lin3e0_fastphi lin3e775_law lin3e775_law lin3e775_budget lin3e775_path lin3e775_seed lin3e775_walk lin3e775_slot lin3e775_drop lin3e776_enough lin3e777_child lin3e777_slot lin3xd0_row lin3exk_contact lin3e271_full lin3e288_reserve.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e15_ucls lin3e570_row lin3e774_residue lin3e38_sz lin3e38_lvl.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e323_land lin3e664_solid lin3e544_head lin3e530_ledger.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e276_trail lin3e530_ledger lin3e544_head lin3e548_cut lin3e720_law lin3e722_price lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_root lin3exi_root lin3e42_fast lin3e767_cross.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope nat_scope.
Local Opaque KR AP lin3e504_hist.due.

From L3 Require Import lin3b1_jump lin3e35_hcr lin3e35_kap lin3e15_cross lin3r13_tlaw.
From L3 Require Import lin3xu2_core lin3xu2_row.
Local Open Scope nat_scope.
Local Notation contact := lin3x05_guard.contact.
Definition bottomOf (back:nat -> Z -> N -> list run -> list run) k (U:list run) : list run :=
 let P:=upperP k in let C:=rootDate k in let '(_,_,a,b):=slots k C in
 match a with Some g => back P (contact k) g (runsB P b (secondOut k C U)) | None => [] end.
(* the scan of a root whose contact is past the last landing of size P: every earlier contact is paid *)
Lemma high_scan k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in let x:=valueAt d r C m in
 7<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (AP P<x<tollL P)%Z -> (9*Z.of_nat P+102<=x-tollL P+tollL (P-1))%Z -> (x-tollL P+tollL (P-1)<=AP (P-1))%Z ->
 highScan d a rs /\ lastPaid P a rs=x /\ removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs x K F Odd Pr Lo Hi.
 destruct (bottom_ready k K) as [V Rap]. fold d r in V. pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & _ & Gap). fold d P in Gap.
 destruct (lin3xe3_root.half_facts k C K Odd) as (E1 & E2 & E3 & E4 & MC & _). fold m in E1,MC.
 pose proof (lin3xe3_root.early_bounds k C K Odd Pr) as Now. fold d r m P in Now.
 destruct (lin3xe3_root.early_paid k C K F Odd Pr) as [Pay New]. fold d r m in Pay,New.
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C i D Cap ltac:(lia) ltac:(lia) ltac:(lia) (le_n _)) (proj2 (Now i ltac:(lia)))). }
 assert (Sol:intact d r C m) by (unfold intact,solid;eapply Forall_impl;[|exact B];intros v Hv;exact (Gap v Hv)).
 destruct (solid_record d r C m D Sol MC) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x) by (unfold lastPaid;rewrite NL,trR_last;exact Last).
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia. reflexivity. }
 split;[|exact (conj LP (conj RL New))].
 pose proof (proj1 Reg) as Big. pose proof (proj1 Pr) as X0.
 assert (AP0:(0<=AP P)%Z) by (pose proof (proj1 (lin3e672_budget.two_landings P Reg));lia).
 assert (Land:(0<=lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x)%Z /\ LandG (dcl d) (P-1) (Z.to_N (lin3e108_end.UKg (P-1)-lin3e108_end.UKg P+x))).
 { assert (HP:P=PL k 1) by reflexivity. pose proof (lin3e38_win.P2_ka k ltac:(lia)) as Size. change (Pnx (PK k)) with (PL k 1) in Size.
   apply (lin3xu2_inst.high_land d x (lin3e679_cfz.bottom_wide k K));[lia|change (dh d) with (k+5);lia|exact (lin3xe3_root.root_residue k C K F Odd)|].
   split.
   - change (Z.of_N (9*N.of_nat (P-1)+108+3)<=x-tollL P+tollL (P-1))%Z. lia.
   - change (ub (dcl d)) with 3%N. change (uD (dcl d)) with 4%Z.
     pose proof (lin3e38_sz.AP_R P Reg) as A0. pose proof (lin3e9_inv.AP_closed (P-1) ltac:(lia)) as A1.
     pose proof (LpN_Z (P-1)) as L1. fold P in Big |- *. lia. }
 unfold highScan. fold P. rewrite LP. split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact B|]. split;[|split;[lia|exact Land]].
 rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. split;[exact (Now i ltac:(lia))|exact (proj2 (Pay i ltac:(lia)))].
Qed.

Local Opaque lin3xd0_row.shortScan highScan.
Local Open Scope Z_scope.
(* one frame for the three laws: a walk of the last row gives the root's exit *)
Lemma root_from n U c back : let k:=level n in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 (7<=k)%nat -> (C mod 2=1)%nat -> atRoot n U c ->
 lastPaid P a rs=contact k -> removelast (newL P a rs)=saved d r (S C) m -> intact d r (S C) m ->
 (forall g R,lin3e776_enough.enoughSlot P g -> walks P a [(gapsOf P rs++[sixGap P],Some g,None)] R [(gapsOf P (removelast (newL P a rs)),None,None)] (back P (contact k) g R)) ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (bottomOf back k U) dst.
Proof.
 intros k C d r m P a rs K Odd (Arr & Rear & _) LP RL New Walks. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a0 & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (lin3exk_root.slots_fee k C K F L12 Odd) as (g & b1 & S1 & Fee). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a0 b.
 change (upperP k) with P in Fee,At.
 pose proof (Walks g (runsB P b1 T) Fee) as Up. rewrite RL in Up. fold a in Up.
 pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. unfold a in Up. rewrite Cash in Up.
 assert (At2:onRoot n (runsB P b1 T) C [(gapsOf P rs++[sixGap P],Some g,None)] c) by exact At.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) (runsB P b1 T) C _ c _ _ (root_room' n C K F) At2 Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold bottomOf. fold C. rewrite S2. change (upperP k) with P. rewrite <-Out. reflexivity.
Qed.
Theorem root_cascade n U c j : let k:=level n in let P:=upperP k in
 (7<=k)%nat -> (rootDate k mod 2=1)%nat -> (k+5+j<P)%nat -> contact k<=AP P -> onStrip P j (contact k) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (bottomOf (fun P=>cascadeBack P j) k U) dst.
Proof.
 intros k P K Odd J Cap On At. pose proof (root_date k K) as F.
 destruct (lin3exk_root.short_scan k (rootDate k) K F Odd Cap) as (Scan & LP & RL & New).
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (root_from n U c _ K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.cascade_low k 3 _ _ g R j ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W.
 exact (W Res On Fee).
Qed.
(* the contact is past AP and its landing at size P - 1 is in range (from 480 X + 60 (9P + 102) on, 15A) *)
Definition pastSlot k := let P:=upperP k in let x:=contact k in
 AP P<x<tollL P /\ 9*Z.of_nat P+102<=x-tollL P+tollL (P-1) /\ x-tollL P+tollL (P-1)<=AP (P-1).
Theorem root_high n U c i : let k:=level n in let P:=upperP k in
 (7<=k)%nat -> (rootDate k mod 2=1)%nat -> (k+5+S i<P)%nat -> pastSlot k -> onStrip P (S i) (contact k) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (bottomOf (fun P=>highBack P i) k U) dst.
Proof.
 intros k P K Odd J (Pr & Lo & Hi) On At. pose proof (root_date k K) as F.
 destruct (high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New).
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (root_from n U c _ K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.high_low k 3 _ _ g R i ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W.
 exact (W Res On Fee).
Qed.
Theorem root_lean n U c i : let k:=level n in let P:=upperP k in
 (7<=k)%nat -> (rootDate k mod 2=1)%nat -> (k+5+S i<P)%nat -> pastSlot k -> 512*scale P<15*lin3e772_index.chargeAt P (contact k) ->
 (let '(_,(q,_,T,_)):=cascadeH P i (contact k) in fellAll q T) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (bottomOf (fun P=>leanBack P i) k U) dst.
Proof.
 intros k P K Odd J (Pr & Lo & Hi) On Fell At. pose proof (root_date k K) as F.
 destruct (high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New).
 pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (root_from n U c _ K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R i ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W.
 exact (W Res On Fell).
Qed.
