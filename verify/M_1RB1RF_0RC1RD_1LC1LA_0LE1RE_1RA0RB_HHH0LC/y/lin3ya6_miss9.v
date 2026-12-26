(* lin3ya6_miss9 (stage lin3ya6): THE MISSING ROOT IS A DIRECT ROOT AT EVERY LEVEL, AND THE ROOT CLASSES WITH ONE GAP (lin3xx4_cover.root_cover10 in the classes of lin3ya6_proot).
     fall_B9, lean_B9 : lin3ya6_miss.fall_B / lean_B with the reading floor f of lin3xx3 (P - f for P / 2), over ANY bottom;
     miss_odd_direct9 : C odd, AP < contact < toll: a direct root, no gap (thin sets empty: lin3xx3_cover, lin3xx1_exact.exact_empty);
     miss_even_direct : lin3xv2_cover.GAP_miss_even k: a direct root (lin3xx4_walk.even_walk_f with lin3ya6_parts.even_B);
     root_by          : from lin3ya6_miss7.root_classes7 and one improvement of its gap list, the classes with a new list G.  A later root cover changes only the lines of root_classes10;
     root_classes10   : direct, again, or lin3xw8_cover.GAP_occ_three6.   Level a variable, no cap. *)
From L3 Require lin3ya6_midroot lin3ya6_miss7 lin3xx1_exact lin3xx1_cover lin3xx3_cover lin3xx3_fall lin3xx3_high lin3xx3_deep lin3xx3_fit lin3xx0_contact lin3xx4_even lin3xx4_walk lin3xx4_cover lin3xt2_even lin3xt2_root lin3xv1_margin lin3e17_law.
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
Theorem fall_B9 n0 f fr : let k:=level (S n0) in lin3xx3_fit.floorOK (upperP k) f -> 7<=k -> rootDate k mod 2=1 -> k+5+(upperP k-f)<upperP k -> lin3xx3_fall.fallAt k f -> RootLawB n0 (lin3xx3_fall.fallR k f fr).
Proof.
 intros k Fo K Odd J Fa. pose proof (lin3xx3_fall.fall_numbers k f Fo K Odd J Fa) as Nm. pose proof Fa as ((Pr0 & Hx & Hi0) & _). destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _). pose proof (proj1 Rg) as Big.
 pose proof (lin3xv9_high.past_slot k K Odd Pr0 Hx) as (Pr & Lo & Hi). apply (lin3ya6_miss.law_B n0 (lin3xx3_fall.fallB k f) fr K Odd). intros B c At. fold k. pose proof (root_date k K) as F.
 destruct (lin3xu2_root.high_scan k (rootDate k) K F Odd Pr Lo Hi) as (Scan & LP & RL & New). pose proof (lin3xe3_root.root_residue k (rootDate k) K F Odd) as Res.
 change (lin3xx3_fall.fallB k f B) with (lin3ya6_class.backB (fun P=>lin3xu2_row.leanBack P (upperP k-f-1)) k B).
 refine (lin3ya6_class.rootB_from (S n0) B c (fun P=>lin3xu2_row.leanBack P (upperP k-f-1)) K Odd At LP RL New _). intros g R Fee.
 assert (J':k+5+S (upperP k-f-1)<upperP k) by (destruct Fo as (_ & _ & Fh & _);pose proof (Nat.div_mod_eq (upperP k) 2);lia).
 pose proof (lin3xu2_inst.lean_low k 3 _ _ g R (upperP k-f-1) ltac:(lia) J' Scan) as W. cbv zeta in W. rewrite LP in W. apply (W Res Hi0).
 change (let '(_,(q,_,T,_)):=lin3xu2_core.cascadeH (upperP k) (upperP k-f-1) (contact k) in lin3xu2_core.fellAll q T).
 cbv zeta in Nm. destruct (lin3xu2_core.cascadeH (upperP k) (upperP k-f-1) (contact k)) as [ws [[[q n] T] v]]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Nm)))))).
Qed.
Theorem lean_B9 n0 f fr : let k:=level (S n0) in 7<=k -> rootDate k mod 2=1 -> lin3xx3_fall.leanAt k f -> RootLawB n0 (lin3xv9_fall.leanR k fr).
Proof.
 intros k K Odd La. destruct (lin3xx3_fall.lean_nums k f K Odd La) as (Rm & _). apply (lin3ya6_miss.law_B n0 (lin3xv9_fall.leanB k) fr K Odd). intros B c At. exact (lin3ya6_miss.leanU_B (S n0) B c K Odd Rm At).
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
Theorem miss_odd_direct9 : C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> lin3ya6_proot.rootDirect n0 z.
Proof.
 intros Odd Pr. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (lin3xx3_cover.floor_ok k K B) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf). set (f:=lin3xx3_cover.ff k) in *. assert (Hf:k+5<f) by (unfold f,lin3xx3_cover.ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 destruct (Z_le_gt_dec (contact k) (9*lin3e774_residue.scale P)) as [H9|H9].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*lin3e774_residue.scale P)) as [H|H].
   + destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*lin3e774_residue.scale (P-f)) (512*lin3e774_residue.scale P*lin3e774_residue.scale (P-f)-40*lin3e774_residue.scale P)) as [Hs|Hs].
     2:{ exfalso. exact (lin3xx3_cover.below_empty n0 z Kz Odd H Hs). }
     pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps.
     assert (E:S (S (P-f-1))=S (P-f)) by lia.
     assert (Hx:exists i,i<=P-f-1 /\ lin3xu2_core.onStrip P (S i) (contact k)).
     { apply lin3xv9_cover.strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by lia. rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P-f)) P ltac:(lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P-f)) with (P-(P-f)) in R1 by lia.
         assert (Sc:(lin3e774_residue.scale (P-(P-f))*lin3e774_residue.scale (P-f)=lin3e774_residue.scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (lin3e774_residue.scale (P-f)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P-f))*lin3e774_residue.scale (P-f)=160*(lin3e774_residue.scale P*lin3e774_residue.scale (P-f))-40*lin3e774_residue.scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P-f)))%Z with (5*(3*lin3xu2_seed.raise P (S (P-f))))%Z by ring. rewrite R1. replace (5*(8*(4*lin3e774_residue.scale P-lin3e774_residue.scale (P-(P-f))))*lin3e774_residue.scale (P-f))%Z with (160*(lin3e774_residue.scale P*lin3e774_residue.scale (P-f))-40*(lin3e774_residue.scale (P-(P-f))*lin3e774_residue.scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by lia. assert (J2:S i+f<=P) by lia.
     destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
     * intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv9_high.highR k i F1). split;[exact (lin3xx3_high.high_walk n0 z mm f i Kz P64 BC M J1 J2 Fo Ps On V)|exact (lin3ya6_miss.high_B n0 i F1 K Odd J1 Ps On)].
     * intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv9_high.highR k i FV). split;[exact (lin3xx3_high.high_walk_three n0 z mm f i Kz P64 BC M J1 J2 Fo Ps On V)|exact (lin3ya6_miss.high_B n0 i FV K Odd J1 Ps On)].
   + assert (J:k+5+(P-f)<P) by lia.
     assert (Dc:lin3xx3_deep.deepFall P f (contact k) \/ ~lin3xx3_deep.deepFall P f (contact k)).
     { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+lin3e774_residue.scale f) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * assert (Fa:lin3xx3_fall.fallAt k f) by (split;[split;[exact Pr|split;[exact H9|lia]]|exact Dy]).
       intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xx3_fall.fallR k f (lin3xv9_fall.exitF k)). split;[exact (lin3xx3_fall.fall_walk n0 z mm f Fo Kz P64 BC Odd J Fa V)|exact (fall_B9 n0 f _ Fo K Odd J Fa)].
     * exfalso. exact (lin3xx1_exact.exact_empty k K Odd (proj2 (proj2 (lin3xx3_cover.above_exact_case n0 z Kz Odd Pr H9 H Dn)))).
 - destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN f)) (lin3e227_upper.tollL P)) as [H|H].
   + assert (La:lin3xx3_fall.leanAt k f) by (split;[pose proof (lin3e774_residue.scale_pos P);lia|exact H]).
     intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xv9_fall.leanR k (lin3xv9_fall.exitF k)). split;[exact (lin3xx3_fall.lean_walk n0 z mm f Fo Kz P64 BC Odd La V)|exact (lean_B9 n0 f _ K Odd La)].
   + exfalso. exact (lin3xx3_cover.toll_empty n0 z Kz Odd (proj2 Pr) H).
Qed.
Theorem miss_even_direct : lin3xv2_cover.GAP_miss_even k -> lin3ya6_proot.rootDirect n0 z.
Proof.
 intros (Ev & H1066 & Ht). pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (lin3xx3_cover.floor_ok k K B) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf). set (f:=lin3xx3_cover.ff k) in *.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P) in *.
 assert (Pr:lin3xt2_root.missE k) by (unfold lin3xt2_root.missE;split;[lia|exact Ht]).
 destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN f)) (lin3e227_upper.tollL P)) as [H|H].
 - intros mm St. pose proof (lin3ya6_proot.vis n0 z mm St) as V. exists (lin3xt2_even.evenR k). split.
   + exact (lin3xx4_walk.even_walk_f n0 z mm f Fo Kz P64 BC (lin3xv1_margin.root_margin3 k K) Ev Pr ltac:(change (4^Z.of_nat P)%Z with (lin3e774_residue.scale P);lia) H V).
   + exact (lin3ya6_parts.even_B n0 K Ev Pr).
 - exfalso. pose proof (lin3e17_law.LpN_Z f) as Lf. fold (lin3e774_residue.scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
   assert (Vm:(2^(8*(Z.of_nat C-1))<=2^(8*Z.of_nat C))%Z) by (apply Z.pow_le_mono_r;lia).
   pose proof (lin3e774_residue.scale_pos f) as F0.
   pose proof (lin3xx4_even.contact_not_toll_even k (8*Z.of_N (lin3b1_jump.LpN f)) K Ev ltac:(lia) ltac:(lia) ltac:(change (lin3e223_place.upperP k) with P;lia)) as Nt.
   change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia.
Qed.
Notation Again := (C mod 4=3 /\ (4*contact k<=23*4^Z.of_nat P)%Z /\ lin3ya6_proot.rootAgain n0 z).
Theorem root_by (G:Prop) : (lin3ya6_miss7.ROOTGAP7 n0 -> lin3ya6_proot.rootDirect n0 z \/ G) -> lin3ya6_proot.rootDirect n0 z \/ Again \/ G.
Proof.
 intro H. destruct (lin3ya6_miss7.root_classes7 n0 z Kz P64) as [D|[A|G7]];[left;exact D|right;left;exact A|].
 destruct (H G7) as [D|G'];[left;exact D|do 2 right;exact G'].
Qed.
Theorem root_classes10 : lin3ya6_proot.rootDirect n0 z \/ Again \/ lin3xw8_cover.GAP_occ_three6 k.
Proof.
 apply root_by. intros [G|[G|[G|[(O & X & _)|G]]]].
 - left. exact (lin3ya6_midroot.mid_direct n0 z Kz P64 G).
 - right. exact G.
 - exfalso. exact (lin3xx1_cover.cell_thin7_empty k ltac:(lia) G).
 - left. exact (miss_odd_direct9 O X).
 - left. exact (miss_even_direct G).
Qed.
End Miss.
