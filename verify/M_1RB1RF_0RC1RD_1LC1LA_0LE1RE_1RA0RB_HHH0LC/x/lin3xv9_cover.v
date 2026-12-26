(* lin3xv9_cover (lin3xv9, 2026-12-25): THE ROOT COVER with the odd missing root in place, over the shared base.
   miss_odd_ok   C odd, AP < x < toll: a root part at one visit and at two, except on thin sets (GAP_thin_odd): x within 8 L_(P/2) of the toll (relative width about 2^-P), and near 512 X the strips past number P/2
                 (15 A within 40 * 2^P of 512 X from below) and the windows of lin3xv9_deep.deep_window above it.
   root_cover5   lin3xv7_cover.root_cover4 with GAP_miss_odd replaced by GAP_thin_odd.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b1_jump lin3xv7_cover lin3xv9_high lin3xv9_three lin3xv9_deep lin3xv9_fall lin3xu9_mark lin3xu2_enter lin3xu9_cast lin3xe3_root lin3ya6_k3 lin3ya8_z_xv2_cover lin3xv2_cover lin3xv5_cover lin3xs4_parts lin3e83_law lin3x05_guard lin3e9_unit lin3e772_index lin3e774_residue lin3e775_seed lin3xu2_seed lin3xu2_core lin3xv7_num lin3xv7_root lin3xv7_three lin3xv7_slot lin3ya6_parts lin3ya6_again lin3x05_one lin3w22_mid lin3e257_measured lin3e504_hist lin3e259_index lin3e786_switch lin3xs4_roots lin3ya8_z_xt2_prod lin3e38_sz lin3e38_lvl lin3e38_win lin3e42_fast lin3f27_link.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Local Notation contact := lin3x05_guard.contact.
Local Notation AP := lin3e9_unit.AP.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation scale := lin3e774_residue.scale.
Section Gaps5.
Variable k : nat.
Local Notation P := (upperP k).
Local Notation x := (contact k).
Local Notation X := (scale P).
Local Notation A15 := (15*lin3e772_index.chargeAt P x)%Z.
(* below the limit: past the strip number P/2;  above it: the register does not fall after P/2 drops, so 15 A is in a window;  at the toll *)
Definition thinBelow : Prop := (512*X*scale (P/2)-40*X<A15*scale (P/2) /\ A15<=512*X)%Z.
Definition thinAbove : Prop := (512*X<A15)%Z /\ ~lin3xv9_deep.deepFall P x /\
 exists t,t<P /\ (8*scale (P-t)-160*scale (P/2+t)<scale t*(A15-512*X)<8*scale (P-t)+15*scale (P/2)+50)%Z.
Definition thinToll : Prop := (lin3e227_upper.tollL P<x+8*Z.of_N (lin3b1_jump.LpN (P/2)))%Z.
Definition GAP_thin_odd : Prop := rootDate k mod 2=1 /\ (AP P<x<lin3e227_upper.tollL P)%Z /\ (thinBelow \/ thinAbove \/ thinToll).
End Gaps5.
(* every price between two edges lies on a strip *)
Lemma strip_find P x : forall m,(15*(lin3e775_seed.lowStart P x)+15*lin3xu2_seed.raise P 1<8*scale P)%Z -> (8*scale P<=15*(lin3e775_seed.lowStart P x+lin3xu2_seed.raise P (S (S m))))%Z ->
 exists i,i<=m /\ lin3xu2_core.onStrip P (S i) x.
Proof.
 induction m as [|m IH];intros Lo Hi.
 - exists 0. split;[lia|]. unfold lin3xu2_core.onStrip. split;[lia|exact Hi].
 - destruct (Z_lt_le_dec (15*(lin3e775_seed.lowStart P x+lin3xu2_seed.raise P (S (S m)))) (8*scale P)) as [H|H].
   + exists (S m). split;[lia|]. exact (conj H Hi).
   + destruct (IH Lo H) as (i & I & On). exists i. split;[lia|exact On].
Qed.
Section Cover5.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma half_room : k+5+P/2<P /\ 976<=P.
Proof.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. destruct (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). pose proof (proj1 Rg) as B. change (lin3e38_lvl.PL k 1) with P in B.
 pose proof (lin3e38_win.P2_ka k ltac:(lia)) as S0. change (Pnx (PK k)) with P in S0. pose proof (Nat.div_mod_eq P 2). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)). lia.
Qed.
Theorem miss_odd_ok mm : lin3xs4_parts.Vis n0 mm -> C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ GAP_thin_odd k.
Proof.
 intros V Odd Pr. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct half_room as (Hr & B).
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 destruct (Z_le_gt_dec (contact k) (9*scale P)) as [H9|H9].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*scale P)) as [H|H].
   + destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*scale (P/2)) (512*scale P*scale (P/2)-40*scale P)) as [Hs|Hs].
     2:{ right. split;[exact Odd|]. split;[exact Pr|]. left. unfold thinBelow. lia. }
     left. pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps.
     assert (E:S (S (P/2-1))=S (P/2)) by (clear - B;pose proof (Nat.div_mod_eq P 2);pose proof (Nat.mod_upper_bound P 2 ltac:(lia));lia).
     assert (Hx:exists i,i<=P/2-1 /\ lin3xu2_core.onStrip P (S i) (contact k)).
     { apply strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by lia. rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P/2)) P ltac:(lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P/2)) with (P-P/2) in R1 by lia.
         assert (Sc:(scale (P-P/2)*scale (P/2)=scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P/2)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (scale (P/2)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P/2))*scale (P/2)=160*(scale P*scale (P/2))-40*scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P/2)))%Z with (5*(3*lin3xu2_seed.raise P (S (P/2))))%Z by ring. rewrite R1. replace (5*(8*(4*scale P-scale (P-P/2)))*scale (P/2))%Z with (160*(scale P*scale (P/2))-40*(scale (P-P/2)*scale (P/2)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by (clear - I Hr E;lia). assert (J2:S i<=P/2) by (clear - I E;lia).
     destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
     * exists C,(lin3xv9_high.highR k i F1). split;[intros _;exact (lin3xv9_high.high_walk n0 z mm i Kz P64 BC M J1 J2 Ps On V)|exact (lin3xv9_high.high_law n0 i F1 K Odd J1 Ps On)].
     * exists C,(lin3xv9_high.highR k i FV). split;[intros _;exact (lin3xv9_three.high_walk_three n0 z mm i Kz P64 BC M J1 J2 Ps On V)|exact (lin3xv9_high.high_law n0 i FV K Odd J1 Ps On)].
   + assert (Dc:lin3xv9_deep.deepFall P (contact k) \/ ~lin3xv9_deep.deepFall P (contact k)).
     { unfold lin3xv9_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P/2-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+scale (P/2)) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * left. assert (Fa:lin3xv9_fall.fallAt k) by (split;[split;[exact Pr|split;[exact H9|lia]]|exact Dy]).
       exists C,(lin3xv9_fall.fallR k (lin3xv9_fall.exitF k)). split;[intros _;exact (lin3xv9_fall.fall_walk n0 z mm Kz P64 BC Odd Hr Fa V)|exact (lin3xv9_fall.fall_law n0 _ K Odd Hr Fa)].
     * right. split;[exact Odd|]. split;[exact Pr|]. right. left. split;[lia|]. split;[exact Dn|].
       pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps. destruct (lin3xv9_high.high_slot k K Odd Ps) as (a & b & G & Sl).
       pose proof (lin3xe3_root.root_residue k C K (root_date k K) Odd) as Res. pose proof (lin3xu2_enter.windowed_root k (contact k) ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
       exact (lin3xv9_deep.deep_window P (k+5) (contact k) a b G Rg M4 ltac:(lia) Hr (lin3xu9_cast.fam_windowed P (k+5) _ W) Sl (Z.gt_lt _ _ H) (conj X0 H9) Dn).
 - destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN (P/2))) (lin3e227_upper.tollL P)) as [H|H].
   + left. assert (La:lin3xv9_fall.leanAt k) by (split;[pose proof (lin3e774_residue.scale_pos P);lia|exact H]).
     exists C,(lin3xv9_fall.leanR k (lin3xv9_fall.exitF k)). split;[intros _;exact (lin3xv9_fall.lean_walk n0 z mm Kz P64 BC Odd La V)|exact (lin3xv9_fall.lean_law n0 _ K Odd La)].
   + right. split;[exact Odd|]. split;[exact Pr|]. right. right. unfold thinToll. lia.
Qed.
Theorem root_cover5 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xv7_cover.GAP_occ_three4 k \/ GAP_thin_odd k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3xv7_cover.root_cover4 n0 z Kz P64 mm V) as [O|[G|[G|[G|G]]]].
 - left. exact O.
 - right. left. exact G.
 - do 2 right. left. exact G.
 - destruct G as (Odd & Pr). destruct (miss_odd_ok mm V Odd Pr) as [O|T];[left;exact O|do 3 right;left;exact T].
 - do 4 right. exact G.
Qed.
End Cover5.
