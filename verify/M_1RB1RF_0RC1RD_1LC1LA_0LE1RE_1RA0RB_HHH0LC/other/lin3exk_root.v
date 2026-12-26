(* lin3exk_root (exploration): THE ROOT STEP OFF THE LINE IN THE SHORT BAND.  Any level (regular or child frame, irr = false), ANY odd root date (1 or 3 mod 4),
   root contact x with 352 X < 15 A <= 472 X (X = 4^P, A = 12P+16+4x; to leading order 88/15 < x/X <= 118/15): the visit at the root ends in a shorter child.
   Same conclusion form as lin3exi_root.root_leanU and lin3xe3_root.root_lean2 (rootAtB). *)
From Coq Require Import List Arith Lia ZArith NArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e93_sweep lin3e0_fastphi lin3e775_law lin3e775_law lin3e775_budget lin3e775_path lin3e775_seed lin3e775_walk lin3e775_slot lin3e775_drop lin3e776_enough lin3e777_child lin3e777_slot lin3xd0_row lin3exk_contact lin3e271_full lin3e288_reserve.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e8_arith lin3e9_inv lin3e11_inv lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper lin3e15_ucls lin3e570_row lin3e774_residue lin3e38_sz lin3e38_lvl.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root lin3e323_land lin3e664_solid lin3e544_head lin3e530_ledger.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e276_trail lin3e530_ledger lin3e544_head lin3e548_cut lin3e720_law lin3e722_price lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_root lin3exi_root lin3e42_fast lin3e767_cross.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope nat_scope.
Local Opaque KR AP lin3e504_hist.due.
Lemma short_scan k C :
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let m:=markerAt 2 C in
 let P:=dP d in let a:=rowIn d r C in let rs:=saved d r C m in
 7<=k -> lin3e548_cut.firstOver k C -> C mod 2=1 -> (valueAt d r C m<=AP P)%Z ->
 lin3xd0_row.shortScan d a rs /\ lastPaid P a rs=valueAt d r C m /\
 removelast (newL P a rs)=saved d r (S C) m /\ intact d r (S C) m.
Proof.
 intros d r m P a rs K F Odd XA0.
 destruct (bottom_ready k K) as [V Rap]. fold d r in V.
 pose proof V as (D & Reg & Cap & Low).
 destruct (bottom_ledger k 3 ltac:(lia)) as (_ & _ & _ & Land & Gap). fold d P in Land,Gap.
 pose proof (bottom_age k C K F) as Age.
 assert (MC:m<=C /\ 2*m<=C+1 /\ C<=2*m).
 { unfold m,markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)). lia. }
 set (x:=valueAt d r C m) in *.
 assert (XA:(x<=AP P)%Z) by exact XA0.
 assert (Now:forall i,i<=m -> (dlo d<=valueAt d r C i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r C i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r C i C m D Cap ltac:(lia) ltac:(lia) (le_n _) I) XA). }
 assert (Old:forall i,i<m -> (dlo d<=valueAt d r (C-1) i<=AP P)%Z).
 { intros i I. split;[exact (floor_value d r (C-1) i V ltac:(lia))|].
   exact (Z.le_trans _ _ _ (mark_order d r (C-1) i C m D Cap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) XA). }
 assert (B:Forall (fun v=>(dlo d<=v<=AP P)%Z) rs).
 { unfold rs,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. rewrite Forall_map,Forall_forall.
   intros i I. apply in_seq in I. exact (Old i ltac:(lia)). }
 assert (Sol:intact d r C m).
 { unfold intact,solid. eapply Forall_impl;[|exact B]. intros v Hv. exact (Gap v Hv). }
 destruct (solid_record d r C m D Sol (proj1 MC)) as [Last Rest]. fold P a in Last,Rest.
 assert (E:List.map gz (passGaps d r C m)=List.map (gOut (KR P)) rs).
 { unfold passGaps,gapsOf. fold P rs. rewrite List.map_map. apply List.map_ext_in. intros v Hv.
   rewrite Forall_forall in B. specialize (Gap v (B v Hv)). unfold gz,gOut. rewrite Z2N.id by lia. lia. }
 assert (NL:newL P a rs=trR (KR P) a (List.map gz (passGaps d r C m))) by (rewrite E;reflexivity).
 assert (LP:lastPaid P a rs=x).
 { unfold lastPaid. rewrite NL,trR_last. exact Last. }
 assert (RL:removelast (newL P a rs)=saved d r (S C) m).
 { rewrite NL,Rest. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
   replace (S C-1) with C by lia. reflexivity. }
 assert (Ne:newL P a rs<>[]).
 { rewrite NL. intro Z0. pose proof (trR_length (KR P) (List.map gz (passGaps d r C m)) a) as Len.
   rewrite Z0 in Len. discriminate. }
 assert (T:Forall (fun v=>(dlo d<=v<=AP P)%Z /\ LandG (dcl d) P (Z.to_N v)) (newL P a rs)).
 { rewrite (app_removelast_last 0%Z Ne). apply Forall_app. split.
   - rewrite RL. unfold saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged.
     replace (S C-1) with C by lia. rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
     split;[exact (Now i ltac:(lia))|].
     exact (bottom_land k C C i K F (le_n _) ltac:(fold m;lia) (Now i ltac:(lia))).
   - constructor;[|constructor]. change (last (newL P a rs) 0%Z) with (lastPaid P a rs). rewrite LP.
     split;[exact (Now m (le_n _))|].
     exact (bottom_land k C C m K F (le_n _) (le_n _) (Now m (le_n _))). }
 split;[|split;[exact LP|split;[exact RL|]]].
 - split;[exact D|]. split;[exact Reg|]. split;[exact Gap|]. split;[exact (conj B T)|].
   fold P a rs. rewrite LP.
   pose proof (Now m (le_n _)) as Xm. pose proof (proj1 V) as (_ & _ & _ & LO & _). fold x in Xm. lia.
 - unfold intact,solid,saved,lin3e530_ledger.ledger,lin3e530_ledger.tagged. replace (S C-1) with C by lia.
   rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I. exact (Gap _ (Now i ltac:(lia))).
Qed.

From L3 Require Import lin3b1_jump lin3exk_row lin3e35_hcr lin3e35_kap.
Local Open Scope Z_scope.
(* the two fees the root can carry hold one frozen word *)
Lemma hold_enough P G a : RegSz P -> lin3e288_reserve.rich P G -> 0<=a -> lin3e776_enough.enoughSlot P (lin3e288_reserve.hold P G a).
Proof.
 intros R Rich A. unfold lin3e288_reserve.rich in Rich. rewrite lin3e93_sweep.p4_eq in Rich.
 pose proof (pow4_L P) as E. rewrite Nat2Z.inj_succ,Z.pow_succ_r in E by lia. pose proof (proj1 R) as Big.
 pose proof (LpN_lin P) as LB.
 unfold lin3e776_enough.enoughSlot,lin3e288_reserve.hold,tollL,gz.
 rewrite (KR_R P R),(UoN_R P R),(KdC_R P R). unfold scale.
 set (X:=4^Z.of_nat P) in *. set (l:=Z.of_N (LpN P)) in *. set (n:=Z.of_nat P) in *.
 assert (J:700*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 replace (256*X*X) with (256*(X*X)) by ring.
 assert (T:forall u v:Z,u<=v -> u<=Z.of_N (Z.to_N v)) by (clear;intros;lia). apply T. lia.
Qed.
Definition shortBottom k (U:list run) : list run :=
 let P:=upperP k in let C:=rootDate k in let '(_,_,a,b):=slots k C in
 match a with Some g => lin3e775_slot.shortBack P (lin3x05_guard.contact k) g (runsB P b (secondOut k C U)) | None => [] end.
Lemma slots_fee k C : (7<=k)%nat -> lin3e548_cut.firstOver k C -> (12<=C)%nat -> (C mod 2=1)%nat ->
 exists g b,slots k C=(markerAt 2 C,sixGap (upperP k),Some g,b) /\ lin3e776_enough.enoughSlot (upperP k) g.
Proof.
 intros K F L O. pose proof (regPL k 1 ltac:(lia)) as R. change (PL k 1) with (upperP k) in R.
 destruct (lin3exi_root.odd_four C O) as [M|M].
 - destruct (lin3x05_slot.slots_step k C K F L M) as (G & a & Rich & A & S1 & _).
   do 2 eexists. split;[exact S1|]. exact (hold_enough _ _ _ R Rich A).
 - pose proof (lin3i24_root.third_slots k C ltac:(lia) L M) as S1. cbv zeta in S1.
   destruct (lin3e722_price.three_prices k C K F L M) as (_ & Y & Z0).
   destruct (lin3e722_price.last_dates C L M) as (D2 & CE).
   replace (S (S (lin3e557_fields.rootAge (S (finalCall C))))) with (markerAt 2 C) in S1
     by (rewrite CE at 1;symmetry;unfold markerAt;apply Nat.div_unique with (r:=0%nat);lia).
   do 2 eexists. split;[exact S1|].
   exact (lin3e776_enough.fee_enough (upperP k) _ _ R (proj1 Y) (proj1 Z0)).
Qed.
Local Opaque lin3xd0_row.shortScan.
Theorem root_short n U c : let k:=level n in let C:=rootDate k in
 (7<=k)%nat -> (C mod 2=1)%nat -> band (upperP k) (lin3x05_guard.contact k) -> atRoot n U c ->
 exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (shortBottom k U) dst.
Proof.
 intros k C K Odd Bd (Arr & Rear & _). pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=lowD k 3) in *. set (r:=lin3e504_hist.due k 0) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c _ K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (slots_fee k C K F L12 Odd) as (g & b1 & S1 & Fee). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EG Ea Eb. subst G a b.
 assert (Ex:lin3x05_guard.contact k=valueAt d r C m) by reflexivity.
 change (upperP k) with P in Bd,Fee,At. rewrite Ex in Bd.
 pose proof (regPL k 1 ltac:(lia)) as Rg. change (PL k 1) with P in Rg.
 pose proof (lin3e777_slot.switch_limit P _ Rg (proj2 Bd)) as Cap.
 destruct (short_scan k C K F Odd Cap) as (Scan & LP & RL & New). fold d r m P in Scan,LP,RL,New.
 pose proof (lin3xe3_root.root_residue k C K F Odd) as Res. fold d r m in Res.
 pose proof (switch_row k 3 (rowIn d r C) (saved d r C m) g (runsB P b1 T) ltac:(lia)) as Up. cbv zeta in Up.
 fold d P in Up. rewrite LP,RL in Up. specialize (Up Scan Res Bd Fee).
 pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 assert (At2:onRoot n (runsB P b1 T) C [(gapsOf P (saved d r C m)++[sixGap P],Some g,None)] c) by exact At.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) (runsB P b1 T) C _ c _ _ (root_room' n C K F) At2 Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold shortBottom. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,<-Out. reflexivity.
Qed.
