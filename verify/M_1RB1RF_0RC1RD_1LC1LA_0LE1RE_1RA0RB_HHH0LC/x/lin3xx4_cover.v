(* lin3xx4_cover (lin3xx4, 2026-12-25): GAP_miss_even IS CLOSED.
   miss_even_ok : C even, 10.66 X < x < toll: a root part.  The reading of the lean rear needs only x + 8 L_ff <= toll (lin3xx4_walk, floor ff k = 8k+72), and the rest
                  toll - x < 8 L_ff is impossible: 2^(8C) divides 3 x + 1192 4^k + 23 (lin3xx4_even.contact_not_toll_even).
   root_cover10 : lin3xx1_exact.root_cover9 without GAP_miss_even: ROOT_OK \/ GAP_mid_one \/ GAP_occ_three6.  Not a statement that the machine never halts. *)
From BusyCoq Require BB62 Individual62 TM.
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xx3_fit lin3xx3_cover lin3xx4_even lin3xx4_walk lin3xx1_exact lin3xt2_even lin3xt2_root lin3xv1_margin lin3e17_law lin3b1_jump.
From Coq Require Import List Arith Lia ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e221_loop lin3e223_place lin3e35_kap lin3e671_law.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e227_upper.tollL rootDate lin3e699_guard.lastTurn upperP lin3e9_unit.AP.
Local Notation contact := lin3x05_guard.contact.
Local Notation scale := lin3e774_residue.scale.
Section Cover10.
Variables (n0 z:nat).
Local Notation k := (level (S n0)).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypotheses (Kz:k=z+7) (P64:(64<=lin3e83_law.pK k)%Z).
Theorem miss_even_ok mm : lin3xs4_parts.Vis n0 mm -> lin3xv2_cover.GAP_miss_even k -> lin3ya8_z_xv2_cover.ROOT_OK n0 z mm.
Proof.
 intros V (Ev & H1066 & Ht). pose proof (lin3xv5_cover.K7 n0 z Kz) as K. pose proof (lin3xv5_cover.Big n0 z Kz) as BC. destruct (lin3xv9_cover.half_room n0 z Kz) as (Hr & B).
 pose proof (lin3xx3_cover.floor_ok k K B) as Fo. destruct (lin3xx3_cover.room_ok k K BC) as (Rm & Uf). set (f:=lin3xx3_cover.ff k) in *.
 pose proof (lin3e42_fast.regA_PL k 1 ltac:(lia)) as (Rg & _). change (lin3e38_lvl.PL k 1) with P in Rg.
 pose proof (lin3e38_sz.AP_R P Rg) as AE. pose proof (lin3e38_sz.L_A P Rg) as LA. pose proof (lin3e38_sz.n_A P Rg) as NA. pose proof (lin3e38_sz.A_big P Rg) as Bg.
 change (4^Z.of_nat P)%Z with (scale P) in *.
 assert (Pr:lin3xt2_root.missE k) by (unfold lin3xt2_root.missE;split;[lia|exact Ht]).
 destruct (Z_le_gt_dec (contact k+8*Z.of_N (lin3b1_jump.LpN f)) (lin3e227_upper.tollL P)) as [H|H].
 - exists C,(lin3xt2_even.evenR k). split.
   + intros _. exact (lin3xx4_walk.even_walk_f n0 z mm f Fo Kz P64 BC (lin3xv1_margin.root_margin3 k K) Ev Pr ltac:(change (4^Z.of_nat P)%Z with (scale P);lia) H V).
   + exact (lin3xt2_even.even_law n0 K Ev Pr).
 - exfalso. pose proof (lin3e17_law.LpN_Z f) as Lf. fold (scale (S f)) in Lf. rewrite lin3e774_residue.scaleS in Lf.
   assert (Vm:(2^(8*(Z.of_nat C-1))<=2^(8*Z.of_nat C))%Z) by (apply Z.pow_le_mono_r;lia).
   pose proof (lin3e774_residue.scale_pos f) as F0.
   pose proof (lin3xx4_even.contact_not_toll_even k (8*Z.of_N (lin3b1_jump.LpN f)) K Ev ltac:(lia) ltac:(lia) ltac:(change (lin3e223_place.upperP k) with P;lia)) as Nt.
   change (lin3e223_place.upperP k) with P in Nt. clear - Nt H. lia.
Qed.
Theorem root_cover10 mm : lin3xs4_parts.Vis n0 mm ->
 lin3ya8_z_xv2_cover.ROOT_OK n0 z mm \/ lin3xv2_cover.GAP_mid_one k \/ lin3xw8_cover.GAP_occ_three6 k.
Proof.
 intro V. destruct (lin3xx1_exact.root_cover9 n0 z Kz P64 mm V) as [O|[G|[G|G]]].
 - left. exact O.
 - right. left. exact G.
 - do 2 right. exact G.
 - left. exact (miss_even_ok mm V G).
Qed.
End Cover10.
