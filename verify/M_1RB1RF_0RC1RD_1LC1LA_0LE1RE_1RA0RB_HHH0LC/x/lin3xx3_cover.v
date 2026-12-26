(* lin3xx3_cover (lin3xx3, 2026-12-25): THE ODD MISSING ROOT WITH ONLY ONE THIN SET LEFT: the exact points above 512 X.
   ff k = 8k + 72 is the floor (lin3xx3_fit.floorOK: 4^ff >= thinF P, the cost of every register the walk meets).  The strips are counted to number P - ff (there: P/2), the fall
   after P - ff drops, the lean fall up to toll - x >= 8 L_ff.  What lin3xv9 left between them is EMPTY by lin3xx0_contact (2^(8(C-1)) divides 3 x + 1192 4^k + 23):
     thinBelow (512 X - 40 4^ff < 15 A <= 512 X) by contact_not_near, thinToll (toll - x < 8 L_ff) by contact_not_toll,
     and every window of deep_window except one exact point per t (thinAboveExact): 15 A = 512 X + 8 4^(P-2t) - 12800 4^k - 2620, 2^(8(C-1)) <= 8 4^(P-2t).
   miss_odd_ok8 : C odd, AP < x < toll: a root part (ROOT_OK: a walk of the machine with the law of the visit), or GAP_thin_odd8.
   root_cover8  : lin3xw8b_cover.root_cover7 with GAP_thin_odd replaced by GAP_thin_odd8.
   false_1124_8 : GAP_thin_odd8 is false at level 1124 (C odd there).  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx3_fit lin3xx3_high lin3xx3_deep lin3xx3_fall lin3xx3_num lin3xx0_contact lin3xx0_root lin3xv9_cover lin3xw8b_cover lin3xw8_cover lin3exi_bottom lin3exi_l1124 lin3exi_inst lin3xw8b_num lin3e714_train lin3ex5_tie lin3e93_sweep lin3e17_law.
From Coq Require Import List Arith Lia ZArith Znumtheory.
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
Definition ff k := 8*k+72.
Section Gaps8.
Variable k : nat.
Local Notation P := (upperP k).
Local Notation x := (contact k).
Local Notation X := (scale P).
Local Notation A15 := (15*lin3e772_index.chargeAt P x)%Z.
Definition thinAboveExact : Prop := exists t,2*t<=P /\ (2^(8*(Z.of_nat (rootDate k)-1))<=8*scale (P-2*t) /\ A15=512*X+8*scale (P-2*t)-12800*4^Z.of_nat k-2620)%Z.
Definition GAP_thin_odd8 : Prop := rootDate k mod 2=1 /\ (AP P<x<lin3e227_upper.tollL P /\ x<=9*X)%Z /\ thinAboveExact.
End Gaps8.
(* the floor and the 2-adic room, any level >= 7 with C >= 16 k + 128 *)
Lemma floor_ok k : 7<=k -> 976<=upperP k -> lin3xx3_fit.floorOK (upperP k) (ff k).
Proof.
 intros K B. pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu. change (lin3e223_place.upperP k) with (upperP k) in Pu.
 pose proof (Z.pow_gt_lin_r 4 (Z.of_nat k) ltac:(lia) ltac:(lia)) as G. set (w:=(4^Z.of_nat k)%Z) in *.
 assert (H2:2*ff k<=upperP k) by (unfold ff;lia).
 split;[lia|]. split;[unfold ff;lia|]. split;[apply Nat.div_le_lower_bound;lia|].
 unfold lin3xw8b_num.thinF,lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. rewrite lin3e93_sweep.p4_eq.
 set (a:=Z.of_nat (4*upperP k+16)).
 assert (A0:(0<=a<=246*w)%Z) by (unfold a;lia).
 assert (A1:(a*a+2<=65536*(w*w))%Z) by nia.
 assert (A2:((a*a+2)^4<=(65536*(w*w))^4)%Z) by (apply Z.pow_le_mono_l;lia).
 assert (E:(4^Z.of_nat (ff k)=4^72*((w*w*(w*w))*(w*w*(w*w))))%Z).
 { unfold ff,w. replace (Z.of_nat (8*k+72)) with (Z.of_nat k*8+72)%Z by lia. rewrite Z.pow_add_r,Z.pow_mul_r by lia. ring. }
 assert (E2:((65536*(w*w))^4=65536^4*((w*w*(w*w))*(w*w*(w*w))))%Z) by ring.
 rewrite E. rewrite E2 in A2. set (q:=(w*w*(w*w))%Z) in *. pose proof (Z.square_nonneg q) as W8.
 set (r:=(q*q)%Z) in *. change (65536^4)%Z with 18446744073709551616%Z in A2. change (4^72)%Z with 22300745198530623141535718272648361505980416%Z. lia.
Qed.
Lemma room_ok k : 7<=k -> 2*(8*k+64)<=rootDate k -> (2^24*scale (ff k)<=2^(8*(Z.of_nat (rootDate k)-1)) /\ 4^Z.of_nat k<=scale (ff k))%Z.
Proof.
 intros K BC. unfold lin3e774_residue.scale. rewrite lin3xx0_root.pow4_two by lia. split.
 - rewrite <-Z.pow_add_r by lia. apply Z.pow_le_mono_r;unfold ff;lia.
 - rewrite lin3xx0_root.pow4_two by lia. apply Z.pow_le_mono_r;unfold ff;lia.
Qed.
Section Cover8.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Lemma below_empty : C mod 2=1 -> (15*lin3e772_index.chargeAt P (contact k)<=512*scale P)%Z ->
 (15*lin3e772_index.chargeAt P (contact k)*scale (P-ff k)>512*scale P*scale (P-ff k)-40*scale P)%Z -> False.
Proof.
 intros Odd H Hs.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
pose proof (lin3xx0_contact.contact_not_near k (40*scale f) K Odd ltac:(lia) ltac:(fold Vv;lia)) as Nr.
         change (lin3e223_place.upperP k) with P in Nr.
         assert (Sc:(scale P=scale f*scale (P-f))%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         rewrite Sc in Hs,H,Nr. set (c:=lin3e772_index.chargeAt P (contact k)) in *. set (F:=scale f) in *. set (y:=scale (P-f)) in *.
         assert (L:((512*(F*y)-15*c)*y<(40*F)*y)%Z) by nia. apply Z.mul_lt_mono_pos_r in L;[|exact Q]. lia.
Qed.
Lemma above_exact_case : C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> (contact k<=9*scale P)%Z -> (15*lin3e772_index.chargeAt P (contact k)>512*scale P)%Z ->
 ~lin3xx3_deep.deepFall P (ff k) (contact k) -> GAP_thin_odd8 k.
Proof.
 intros Odd Pr H9 H Dn.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 assert (J:k+5+(P-f)<P) by lia.
 split;[exact Odd|]. split;[split;[exact Pr|exact H9]|].
       pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps. destruct (lin3xv9_high.high_slot k K Odd Ps) as (a & b & G & Sl).
 pose proof (lin3xe3_root.root_residue k C K (root_date k K) Odd) as Res. pose proof (lin3xu2_enter.windowed_root k (contact k) ltac:(lia) Res) as W. change (lin3e38_lvl.PL k 1) with P in W.
 destruct (lin3xx3_deep.deep_window P f (k+5) (contact k) a b G Fo Rg M4 ltac:(lia) J (lin3xu9_cast.fam_windowed P (k+5) _ W) Sl (Z.gt_lt _ _ H) (conj X0 H9) Dn) as (t & Tl & Win).
 pose proof (lin3xx0_contact.contact_below_far k K Odd) as Far. pose proof (lin3xx0_contact.contact_two_adic k K Odd) as Two. change (lin3e223_place.upperP k) with P in Far.
 pose proof (lin3xx0_contact.upper_u k ltac:(lia)) as Pu. change (lin3e223_place.upperP k) with P in Pu.
 destruct (lin3xx0_contact.odd_window k K Odd) as (a2 & A2 & Ra & Cz).
 assert (VP:(0<=Vv<=2*Z.of_nat P+9)%Z) by (pose proof (lin3xx0_contact.two_room k K Odd) as TR;change (lin3e223_place.upperP k) with P in TR;unfold Vv;lia).
 pose proof (lin3xx3_num.below_div Vv (Z.of_nat k) (Z.of_nat P) (contact k) VP ltac:(lia) Pu Two) as Dv.
 unfold lin3e772_index.chargeAt in Far. unfold lin3e772_index.chargeAt in Win. fold Vv in Far. change (4^Z.of_nat P)%Z with (scale P) in Dv.
 set (D:=(15*(12*Z.of_nat P+16+4*contact k)-512*scale P)%Z) in *.
 assert (D0:(0<D)%Z) by (unfold lin3e772_index.chargeAt in H;unfold D;lia).
 destruct (lin3xx3_num.window_split P f t D Tl Win) as [(T2 & Lo & Hi)|(T2 & Sm)].
 * exists t. assert (Ys:(8*scale (P-2*t)=2^(2*Z.of_nat (P-2*t)+3))%Z) by (unfold lin3e774_residue.scale;rewrite lin3xx0_root.pow4_two by lia;rewrite Z.pow_add_r by lia;change (2^3)%Z with 8%Z;ring).
    rewrite Ys in Lo,Hi.
    destruct (lin3xx3_num.above_exact Vv (2*Z.of_nat (P-2*t)+3) D (4^Z.of_nat k) (scale f) _ ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) eq_refl Dv Far (conj Lo Hi) ltac:(lia)) as (Vs & De).
    split;[exact T2|]. rewrite Ys. split;[apply Z.pow_le_mono_r;lia|]. unfold lin3e772_index.chargeAt. unfold D in De. lia.
 * exfalso. lia.
Qed.
Lemma toll_empty : C mod 2=1 -> (contact k<lin3e227_upper.tollL P)%Z -> (contact k+8*Z.of_N (lin3b1_jump.LpN (ff k))>lin3e227_upper.tollL P)%Z -> False.
Proof.
 intros Odd Pr H.
 pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
 pose proof (lin3xx0_contact.contact_not_toll k (8*Z.of_N (lin3b1_jump.LpN f)) K Odd ltac:(lia) ltac:(fold Vv;lia) ltac:(change (lin3e223_place.upperP k) with P;lia)) as Nt.
 change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia.
Qed.
Theorem miss_odd_ok8 mm : lin3xs4_parts.Vis n0 mm -> C mod 2=1 -> (AP P<contact k<lin3e227_upper.tollL P)%Z -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ GAP_thin_odd8 k.
Proof.
 intros V Odd Pr. pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (floor_ok k K B) as Fo. destruct (room_ok k K BC) as (Rm & Uf). set (f:=ff k) in *. assert (Hf:k+5<f) by (unfold f,ff;lia).
 assert (H2f:2*f<=P) by (destruct Fo as (_ & _ & F2 & _);pose proof (Nat.div_mod_eq P 2);lia).
 set (Vv:=(8*(Z.of_nat C-1))%Z) in *. pose proof (lin3e774_residue.scale_pos f) as F0.
 destruct (lin3xv7_root.root_nums k K Odd) as (Rg & _ & M4 & X3 & X0).
 destruct (Z_le_gt_dec (contact k) (9*scale P)) as [H9|H9].
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)) (512*scale P)) as [H|H].
   + destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt P (contact k)*scale (P-f)) (512*scale P*scale (P-f)-40*scale P)) as [Hs|Hs].
     2:{ exfalso. exact (below_empty Odd H Hs). }
     left. pose proof (lin3xv9_high.past_slot k K Odd Pr H9) as Ps.
     assert (E:S (S (P-f-1))=S (P-f)) by lia.
     assert (Hx:exists i,i<=P-f-1 /\ lin3xu2_core.onStrip P (S i) (contact k)).
     { apply lin3xv9_cover.strip_find.
       - pose proof (lin3xu2_seed.raise_closed 1 P ltac:(lia)) as R1. replace (S P-1) with P in R1 by lia. rewrite lin3e774_residue.scaleS in R1.
         pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg. change (4^Z.of_nat P)%Z with (scale P) in *.
         unfold lin3e775_seed.lowStart,lin3e772_index.chargeAt. lia.
       - rewrite E. pose proof (lin3xu2_seed.raise_closed (S (P-f)) P ltac:(lia)) as R1. rewrite lin3e774_residue.scaleS in R1. replace (S P-S (P-f)) with (P-(P-f)) in R1 by lia.
         assert (Sc:(scale (P-(P-f))*scale (P-f)=scale P)%Z) by (rewrite <-lin3e774_residue.scale_add;f_equal;lia). pose proof (lin3e774_residue.scale_pos (P-f)) as Q.
         apply (Z.mul_le_mono_pos_r _ _ (scale (P-f)) Q).
         assert (R2:(15*lin3xu2_seed.raise P (S (P-f))*scale (P-f)=160*(scale P*scale (P-f))-40*scale P)%Z).
         { replace (15*lin3xu2_seed.raise P (S (P-f)))%Z with (5*(3*lin3xu2_seed.raise P (S (P-f))))%Z by ring. rewrite R1. replace (5*(8*(4*scale P-scale (P-(P-f))))*scale (P-f))%Z with (160*(scale P*scale (P-f))-40*(scale (P-(P-f))*scale (P-f)))%Z by ring. rewrite Sc. reflexivity. }
         unfold lin3e775_seed.lowStart. lia. }
     destruct Hx as (i & I & On). assert (J1:k+5+S i<P) by lia. assert (J2:S i+f<=P) by lia.
     destruct (lin3xv9_fall.odd_cases _ Odd) as [M|M].
     * exists C,(lin3xv9_high.highR k i F1). split;[intros _;exact (lin3xx3_high.high_walk n0 z mm f i Kz P64 BC M J1 J2 Fo Ps On V)|exact (lin3xv9_high.high_law n0 i F1 K Odd J1 Ps On)].
     * exists C,(lin3xv9_high.highR k i FV). split;[intros _;exact (lin3xx3_high.high_walk_three n0 z mm f i Kz P64 BC M J1 J2 Fo Ps On V)|exact (lin3xv9_high.high_law n0 i FV K Odd J1 Ps On)].
   + assert (J:k+5+(P-f)<P) by lia.
     assert (Dc:lin3xx3_deep.deepFall P f (contact k) \/ ~lin3xx3_deep.deepFall P f (contact k)).
     { unfold lin3xx3_deep.deepFall. destruct (lin3xu2_core.cascadeH P (P-f-1) (contact k)) as [ws [[[q n] T] v]]. destruct (Z_le_dec (T+8*Z.of_N (lin3b1_jump.LpN q)+6+scale f) 0) as [Y|Y];[left|right];exact Y. }
     destruct Dc as [Dy|Dn].
     * left. assert (Fa:lin3xx3_fall.fallAt k f) by (split;[split;[exact Pr|split;[exact H9|lia]]|exact Dy]).
       exists C,(lin3xx3_fall.fallR k f (lin3xv9_fall.exitF k)). split;[intros _;exact (lin3xx3_fall.fall_walk n0 z mm f Fo Kz P64 BC Odd J Fa V)|exact (lin3xx3_fall.fall_law n0 f _ Fo K Odd J Fa)].
     * right. exact (above_exact_case Odd Pr H9 H Dn).
 - destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN f)) (lin3e227_upper.tollL P)) as [H|H].
   + left. assert (La:lin3xx3_fall.leanAt k f) by (split;[pose proof (lin3e774_residue.scale_pos P);lia|exact H]).
     exists C,(lin3xv9_fall.leanR k (lin3xv9_fall.exitF k)). split;[intros _;exact (lin3xx3_fall.lean_walk n0 z mm f Fo Kz P64 BC Odd La V)|exact (lin3xx3_fall.lean_law n0 f _ K Odd La)].
   + exfalso. exact (toll_empty Odd (proj2 Pr) H).
Qed.
Theorem root_cover8 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k \/ lin3xw8b_cover.GAP_cell_thin7 k \/ GAP_thin_odd8 k \/ lin3xv2_cover.GAP_miss_even k.
Proof.
 intro V. destruct (lin3xw8b_cover.root_cover7 n0 z Kz P64 mm V) as [O|[G|[G|[G|[G|G]]]]].
 - left. exact O.
 - right. left. exact G.
 - do 2 right. left. exact G.
 - do 3 right. left. exact G.
 - destruct G as (Odd & Pr & _). destruct (miss_odd_ok8 mm V Odd Pr) as [O|T];[left;exact O|do 4 right;left;exact T].
 - do 5 right. exact G.
Qed.
End Cover8.
(* the gap is false at a real level *)
Lemma lean_false8 k : lin3exi_bottom.leanBand k -> ~GAP_thin_odd8 k.
Proof.
 intros (Lo & _) (_ & _ & t & T2 & _ & E). change (lin3e223_place.upperP k) with (upperP k) in Lo.
 pose proof (lin3xu9_mark.scale_mono (upperP k-2*t) (upperP k) ltac:(lia)) as M. unfold lin3e774_residue.scale in M. unfold lin3e772_index.chargeAt in E. unfold lin3e774_residue.scale in E.
 pose proof (Z.pow_nonneg 4 (Z.of_nat k) ltac:(lia)). lia.
Qed.
Local Opaque GAP_thin_odd8 lin3exi_bottom.leanBand.
Theorem false_1124_8 : rootDate 1124 mod 2=1 /\ ~GAP_thin_odd8 1124.
Proof. exact (conj lin3exi_inst.odd_1124 (lean_false8 1124 (proj1 (proj2 lin3exi_l1124.level_1124)))). Qed.
