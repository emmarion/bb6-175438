(* lin3ya6_miss (stage lin3ya6): THE MISSING ROOT AT AN ODD DATE AS A DIRECT ROOT (lin3xv9_cover.miss_odd_ok in the classes of lin3ya6_proot).
     high_B, fall_B, leanU_B : the arrivals lin3xu2_root.root_high, root_lean and lin3exi_root.root_leanU over ANY bottom B (the first two through lin3ya6_class.rootB_from, the third its own text), so the three laws of lin3xv9 are RootLawB;
     miss_odd_direct : C odd, AP < contact < toll: a direct root (all four exit fronts, F1 at C = 1 and FV at C = 3 on the strips, FV and F1 past 512 X), or lin3xv9_cover.GAP_thin_odd;
     cell_direct     : C = 3 mod 4, 399.9 X < 15 A <= 472 X: a direct root (front FV), or lin3xw8_cover.GAP_cell_thin;
     root_classes6   : lin3ya6_class.root_classes with GAP_miss_odd replaced by GAP_thin_odd, and GAP_occ_three4 by GAP_occ_three6 and GAP_cell_thin.  Level a variable, no cap. *)
From L3 Require lin3xu2_row lin3xu2_row lin3ya6_class lin3ya6_proot lin3ya6_parts lin3xw8_cover lin3xw8_root lin3xw8_pick lin3xv9_cover lin3xv9_walk lin3xv9_high lin3xv9_three lin3xv9_deep lin3xv9_fall lin3xt2_site lin3xi2_seed lin3xu2_inst lin3e772_index lin3e42_fast lin3xv2_cover lin3xv5_cover lin3xv7_cover lin3xv7_root lin3xu2_core lin3xu2_seed lin3e774_residue lin3e775_seed lin3e83_law lin3e38_sz.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e34_tr lin3e221_loop lin3e223_place lin3e20_zone lin3e41_tow lin3e525_tick lin3e227_upper.
From L3 Require Import lin3e573_order lin3e594_prefix lin3e668_law lin3e671_law lin3e259_index lin3e257_measured lin3e669_origin lin3e669_align lin3e669_entry lin3e672_lean lin3e673_free lin3e716_rear lin3e716_fields lin3e720_land lin3e786_switch lin3e786_fields lin3v09_root.
From L3 Require lin3e504_hist lin3e504_class lin3e91_chain lin3e318_three lin3e323_land lin3e323_base lin3e530_ledger lin3e544_head lin3e548_cut lin3e594_pass lin3e664_solid lin3e665_align lin3e672_budget lin3e675_drop lin3e679_cfz lin3e695_base lin3e695_drop lin3e717_cap lin3e720_law lin3i24_root lin3x05_guard lin3x05_one lin3x05_slot lin3xe3_num lin3xe3_walk lin3xe3_root lin3exi_walk lin3v10_slot.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt passGaps upperP slots tollL AP KR lin3exi_walk.leanRear secondOut lin3e540_touch.atDate.
Local Notation low k := (lowD k 3).
Local Notation seed k := (lin3e504_hist.due k 0).
Local Notation contact := lin3x05_guard.contact.
From L3 Require Import lin3exi_root.
Local Notation atRootB := lin3xi2_seed.atRootB.
Local Notation RootLawB := lin3ya6_parts.RootLawB.
Theorem leanU_B n B c : let k:=level n in
 7<=k -> rootDate k mod 2=1 -> roomy k -> atRootB n B c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB n (lin3xv9_fall.leanB k B) dst.
Proof.
 intros k K Odd (Hi & Rm) (Arr & Rear & _). set (C:=rootDate k) in *. pose proof (root_date k K) as F. fold C in F,Arr,Rear.
 pose proof (lin3x05_one.root_large k K) as L12. fold C in L12.
 set (d:=low k) in *. set (r:=seed k) in *. set (m:=markerAt 2 C) in *. set (P:=dP d).
 destruct (landed_fields n C c B K F Arr Rear) as (G & a & b & T & (Fields & Vis & Out) & I & At).
 fold k in Vis,Out. fold C in Out. fold k d r m in I,At.
 destruct (slots_six k C K L12 Odd) as (m1 & a1 & b1 & S1). pose proof S1 as S2. rewrite S1 in Vis. injection Vis as EM EG Ea Eb. subst G a b.
 assert (Ex:contact k=valueAt d r C m) by reflexivity.
 pose proof (lin3xe3_root.big_up k K) as Big. change (upperP k) with P in Big,Hi,Rm,At. rewrite Ex in Hi,Rm.
 assert (Pr:(AP P<valueAt d r C m<tollL P)%Z) by (split;[exact (room_over P _ Big Rm)|exact Hi]).
 destruct (lin3xe3_root.early_paid k C K F Odd Pr) as [Pay New]. fold d r m in Pay,New.
 pose proof (proj2 (lin3e695_drop.aligned_drop d _ (lin3e695_base.root_lined k K) (lin3xe3_root.root_residue k C K F Odd) Pr)) as Dr.
 fold d r m in Dr. fold P in Dr.
 destruct (lin3xe3_root.half_facts k C K Odd) as (_ & _ & _ & _ & MC & _). fold m in MC.
 pose proof (lin3exi_walk.slot_leanU d r C m _ a1 b1 T (proj1 (bottom_ready k K)) Big MC I Pay Pr Rm Dr) as Up.
 fold P in Up. pose proof (root_cash k C ltac:(lia)) as Cash. fold d r in Cash. rewrite Cash in Up.
 destruct (free_walk n (lin3e91_chain.Fb1R (S n)) T C _ c _ _ (root_room' n C K F) At Up) as (dst & Run & End).
 exists dst. split;[exact Run|]. unfold lin3xe3_root.rootAtB. fold k C d r. rewrite (lin3x05_slot.mark_odd C Odd). fold m.
 eexists. eexists. split;[exact End|]. split;[exact New|].
 unfold lin3xv9_fall.leanB. fold C. rewrite S2. change (upperP k) with P. rewrite Ex,<-Out. unfold afterLean,fall. cbn [runsZ runsA runsB]. fold d P. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Theorem law_B n0 (back:list run->list run) f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 ->
 (forall B c,atRootB (S n0) B c -> exists dst,c -[tm]->+ dst /\ lin3xe3_root.rootAtB (S n0) (back B) dst) -> RootLawB n0 (lin3xt2_prod.mkG (S (rootDate k)) (markerAt 2 (rootDate k)) back f).
Proof.
 intros k K Odd St B c At. destruct (St B c At) as (mid & R1 & (R & w & On' & Kp)). fold k in On',Kp.
 assert (L:lin3xt2_site.leftAt (S n0) (back B) mid).
 { exists R,w. split;[exact On'|]. fold k. rewrite <-(lin3x05_slot.mark_odd _ Odd). exact Kp. }
 destruct (lin3xt2_site.left_site (S n0) _ mid K L) as (dst & R2 & S2). fold k in S2. exists dst. split;[exact (progress_trans _ _ _ _ R1 R2)|exact S2].
Qed.
Theorem high_B n0 i f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> k+5+S i<upperP k -> lin3xu2_root.pastSlot k -> lin3xu2_core.onStrip (upperP k) (S i) (contact k) -> RootLawB n0 (lin3xv9_high.highR k i f).
Proof.
 intros k K Odd J (Pr & Lo & Hi) On. apply (law_B n0 (lin3xv9_high.highB k i) f K Odd). intros B c At. fold k. pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New). pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 refine (lin3ya6_class.rootB_from (S n0) B c (fun P=>lin3xu2_row.highBack P i) K Odd At LP RL New _). intros g R Fee.
 pose proof (lin3xu2_inst.high_low k 3 _ _ g R i ltac:(lia) J Scan) as W. cbv zeta in W. rewrite LP in W. exact (W Res On Fee).
Qed.
Theorem fall_B n0 f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> k+5+upperP k/2<upperP k -> lin3xv9_fall.fallAt k -> RootLawB n0 (lin3xv9_fall.fallR k f).
Proof.
 intros k K Odd J Fa. pose proof (lin3xv9_fall.fall_numbers k K Odd J Fa) as Nm. pose proof Fa as ((Pr0 & Hx & Hi0) & _). destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (proj1 Rg) as Big.
 pose proof (lin3xv9_high.past_slot k K Odd Pr0 Hx) as (Pr & Lo & Hi). apply (law_B n0 (lin3xv9_fall.fallB k) f K Odd). intros B c At. fold k. pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New). pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 change (lin3xv9_fall.fallB k B) with (lin3ya6_class.backB (fun P=>lin3xu2_row.leanBack P (upperP k/2-1)) k B).
 refine (lin3ya6_class.rootB_from (S n0) B c (fun P=>lin3xu2_row.leanBack P (upperP k/2-1)) K Odd At LP RL New _). intros g R Fee.
 assert (J':k+5+S (upperP k/2-1)<upperP k) by (pose proof (Nat.div_mod_eq (upperP k) 2);pose proof (Nat.mod_upper_bound (upperP k) 2 ltac:(lia));lia).
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R (upperP k/2-1) ltac:(lia) J' Scan) as W. cbv zeta in W. rewrite LP in W. apply (W Res Hi0).
 change (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH (upperP k) (upperP k/2-1) (contact k) in lin3xu2_core.fellAll q T).
 cbv zeta in Nm. destruct (lin3xu2_core.cascadeH (upperP k) (upperP k/2-1) (contact k)) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
Qed.
Theorem lean_B n0 f : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> lin3xv9_fall.leanAt k -> RootLawB n0 (lin3xv9_fall.leanR k f).
Proof.
 intros k K Odd La. destruct (lin3xv9_fall.lean_nums k K Odd La) as (Rm & _). apply (law_B n0 (lin3xv9_fall.leanB k) f K Odd). intros B c At. exact (leanU_B (S n0) B c K Odd Rm At).
Qed.
Section Miss.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Theorem miss_odd_direct : C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> lin3ya6_proot.rootDirect n0 z \/ lin3xv9_cover.GAP_thin_odd k.
Proof.
 intros Odd Pr. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 destruct (Z_le_gt_dec (contact k) (9*lin3e774_residue.scale P)) as [H9|H9].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*lin3e774_residue.scale P)) as [H|H].
   + destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*lin3e774_residue.scale (P/2)) (512*lin3e774_residue.scale P*lin3e774_residue.scale (P/2)-40*lin3e774_residue.scale P)) as [Hs|Hs].
     2:{ right. split;[exact Odd|]. split;[exact Pr|]. left. unfold lin3xv9_cover.thinBelow. lia. }
     left. pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps.
     assert (E:S (S (P/2-1))=S (P/2)) by (clear - B;pose proof (Nat.div_mod_eq P 2);pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia).
     assert (Hx:exists i,i<=P/2-1 /\ lin3xu2_core.onStrip P (S i) (contact k)).
     { apply lin3xv9_cover.strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by lia. rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P/2)) P ltac:(lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P/2)) with (P-P/2) in R1 by lia.
         assert (Sc:(lin3e774_residue.scale (P-P/2)*lin3e774_residue.scale (P/2)=lin3e774_residue.scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P/2)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (lin3e774_residue.scale (P/2)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P/2))*lin3e774_residue.scale (P/2)=160*(lin3e774_residue.scale P*lin3e774_residue.scale (P/2))-40*lin3e774_residue.scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P/2)))%Z with (5*(3*lin3xu2_seed.raise P (S (P/2))))%Z by ring. rewrite R1. replace (5*(8*(4*lin3e774_residue.scale P-lin3e774_residue.scale (P-P/2)))*lin3e774_residue.scale (P/2))%Z with (160*(lin3e774_residue.scale P*lin3e774_residue.scale (P/2))-40*(lin3e774_residue.scale (P-P/2)*lin3e774_residue.scale (P/2)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by (clear - I Hr E;lia). assert (J2:S i<=P/2) by (clear - I E;lia).
     destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
     * intros mm St. exists (lin3xv9_high.highR k i F1). split;[exact (lin3xv9_high.high_walk n0 z mm i Kz P64 BC M J1 J2 Ps On (lin3ya6_proot.vis n0 z mm St))|exact (high_B n0 i F1 K Odd J1 Ps On)].
     * intros mm St. exists (lin3xv9_high.highR k i FV). split;[exact (lin3xv9_three.high_walk_three n0 z mm i Kz P64 BC M J1 J2 Ps On (lin3ya6_proot.vis n0 z mm St))|exact (high_B n0 i FV K Odd J1 Ps On)].
   + assert (Dc:lin3xv9_deep.deepFall P (contact k) \/ ~lin3xv9_deep.deepFall P (contact k)).
     { unfold lin3xv9_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P/2-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+lin3e774_residue.scale (P/2)) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * left. assert (Fa:lin3xv9_fall.fallAt k) by (split;[split;[exact Pr|split;[exact H9|lia]]|exact Dy]).
       intros mm St. exists (lin3xv9_fall.fallR k (lin3xv9_fall.exitF k)). split;[exact (lin3xv9_fall.fall_walk n0 z mm Kz P64 BC Odd Hr Fa (lin3ya6_proot.vis n0 z mm St))|exact (fall_B n0 _ K Odd Hr Fa)].
     * right. split;[exact Odd|]. split;[exact Pr|]. right. left. split;[lia|]. split;[exact Dn|].
       pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps. destruct (lin3xv9_high.high_slot k K Odd Ps) as (a & b & G & Sl).
       pose proof (lin3xe3_root.root_residue k C K (root_date k K) Odd) as Res. pose proof (lin3xu2_enter.windowed_root k (contact k) ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
       exact (lin3xv9_deep.deep_window P (k+5) (contact k) a b G Rg M4 ltac:(lia) Hr (lin3xu9_cast.fam_windowed P (k+5) _ W) Sl (Z.gt_lt _ _ H) (conj X0 H9) Dn).
 - destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN (P/2))) (lin3e227_upper.tollL P)) as [H|H].
   + left. assert (La:lin3xv9_fall.leanAt k) by (split;[pose proof (lin3e774_residue.scale_pos P);lia|exact H]).
     intros mm St. exists (lin3xv9_fall.leanR k (lin3xv9_fall.exitF k)). split;[exact (lin3xv9_fall.lean_walk n0 z mm Kz P64 BC Odd La (lin3ya6_proot.vis n0 z mm St))|exact (lean_B n0 _ K Odd La)].
   + right. split;[exact Odd|]. split;[exact Pr|]. right. right. unfold lin3xv9_cover.thinToll. lia.
Qed.
(* second strip of GAP_occ_three4 (C = 3 mod 4, 399.9 X < 15 A <= 472 X): lin3xw8_cover.cell_cover in the classes; rung 0 of the ladder over any bottom (lin3ya6_class.rung_B), exit front FV *)
Theorem cell_direct : C mod 4=3 -> (3999*4^Z.of_nat P<150*(12*Z.of_nat P+16+4*contact k))%Z -> (15*(12*Z.of_nat P+16+4*contact k)<=472*4^Z.of_nat P)%Z -> lin3ya6_proot.rootDirect n0 z \/ lin3xw8_cover.GAP_cell_thin k.
Proof.
 intros M Lo Hi. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. pose proof (lin3xv7_cover.odd_three _ M) as Odd.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & _ & X3 & X0).
 assert (Cap:(contact k<=AP P)%Z).
 { pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.A_big P Rg) as Bg. lia. }
 destruct (lin3xv7_cover.rung_of n0 z Kz Odd Cap ltac:(lia)) as [(_ & On)|(H & _)];[|lia].
 destruct (lin3xv7_cover.rung_room n0 z Kz 0 ltac:(lia)) as (J1 & _).
 destruct (lin3xw8_cover.rest_facts k K M ltac:(lia) Cap On) as (L & Ne & Res & Up).
 destruct (lin3xw8_pick.pick P _ L Ne Res Up) as [T|RC];[right;split;[exact M|split;[lia|exact T]]|left].
 intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv7_root.casR k 0 FV). split.
 - destruct RC as [R|R];[exact (lin3xw8_root.room0_walk n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)|exact (lin3xw8_root.rung0_walk n0 z mm Kz P64 BC M ltac:(lia) Cap On R V)].
 - exact (lin3ya6_class.rung_B n0 0 FV K Odd J1 Cap On).
Qed.
Definition ROOTGAP6 : Prop := lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8_cover.GAP_cell_thin k \/ lin3xv9_cover.GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Theorem root_classes6 : lin3ya6_proot.rootDirect n0 z \/ (C mod 4=3 /\ (4*contact k<=23*4^Z.of_nat P)%Z /\ lin3ya6_proot.rootAgain n0 z) \/ ROOTGAP6.
Proof.
 unfold ROOTGAP6. destruct (lin3ya6_class.root_classes n0 z Kz P64) as [D|[A|[G|[(M & [S1|S2])|[(O & X)|G]]]]];[left;exact D|right;left;exact A|do 2 right;left;exact G|do 3 right;left;exact (conj M S1)| | |do 6 right;exact G].
 - destruct (cell_direct M (proj1 S2) (proj2 S2)) as [D|T];[left;exact D|do 4 right;left;exact T].
 - destruct (miss_odd_direct O X) as [D|T];[left;exact D|do 5 right;left;exact T].
Qed.
End Miss.
