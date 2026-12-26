(* lin3xx2_rest (stage lin3xx2, by hand): EVERY LATE LINE STOP HAS A STEP, whatever the last visit does with marker 0 (kept, leaned or spent); the number tests of marker 0 at the date Q+1 are not needed.
   leanStop N      : latePass and AP < x0 < toll (the third ending, exit_lean).
   late_split      : latePass and 5 w < 2^pK k (always so above R = 5) : lateStop, leanStop or goneStop.
   late_any        : goneG (class, turn, room, root, sizes, marker 0 kept at Q, table), the table run to the visit Q+1, and latePass : stepFrom N.
   lean_rest       : the rest of the leaned ending alone, any stop tag of the record.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e227_upper lin3e257_measured lin3e259_index lin3e573_order lin3e584_row lin3e659_bound lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h17_e546_gate lin3h92_meter lin3h94_tail lin3i22_rear lin3i39_rows lin3i42_link lin3i43_size lin3v05_band lin3v06_coarse lin3i48_shape lin3i49_form lin3ex6_open lin3e93_sweep lin3v05_end lin3v19_floor lin3v20_mid lin3v23_chain lin3v23_low lin3w03_size lin3xs6_z_w03_size lin3w48_c_y01g_num lin3ya0_z_w48_c_y01g_num lin3x03_mid lin3x03_tape lin3x07_site lin3xs6_z_x07_four lin3xs6_z_x07_short lin3xs6_z_x07_site lin3x10_leanroot lin3x11_line lin3x14_line lin3xs6_z_x14_line lin3x21_open lin3x31_empty lin3xs6_z_x31_line lin3x32_frame lin3x32_line lin3xb7_link lin3xs6_z_xb7_link lin3xg2_call lin3xs6_z_xg2_kind lin3xs8_lband lin3xs6_z_x14_guard lin3xe1_wire lin3ya0_width lin3ya0_z_xg2_level lin3xs6_z_ex6u_base lin3ya3_z_xs4_line lin3ya7_exit lin3ya7_step lin3ya7_roots.
From L3 Require lin3e83_law lin3ya7_rest lin3xx2_exit lin3xw5_facts lin3xw5_cover.
From L3 Require Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place lin3y01h_cap lin3ex6u_base lin3xg2_level lin3ya0_free lin3ya3_line lin3ya3_lstop lin3ya7_exit lin3ya7_step lin3ya7_roots.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Local Notation FV := lin3f27_link.FV.
Local Notation FE := lin3f27_link.FE.
Local Notation F1 := lin3f27_link.F1.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation topT n z := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation QLn n := (lastTurnL (level n)).
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation qeLift := lin3xs6_z_x07_four.qeLift.
Local Notation u4 n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lastTurnL (level n)))))))).
Local Notation goneStop := lin3ya7_rest.goneStop.
Local Notation stepFrom := lin3ya7_rest.stepFrom.
Local Notation goneG := lin3ya7_rest.goneG.
Local Notation headG := lin3ya7_rest.headG.
Definition leanStop (N:nat) : Prop := latePass N /\ (lin3e9_unit.AP (upn N)<lastValue N<lin3e227_upper.tollL (upn N))%Z.
Theorem late_split N : 9<=level N -> latePass N -> (5*(266864896*lin3h92_meter.measuredL (level N) (QLn N))<=2^lin3e83_law.pK (level N))%Z ->
 lin3xw5_cover.lateStop N \/ leanStop N \/ goneStop N.
Proof.
 intros K9 LP Lo. pose proof (lin3xw5_facts.fee_next (level N) K9 Lo) as Fee. unfold lin3xw5_cover.lateStop,leanStop,goneStop.
 change (lin3xw5_facts.mark0 (level N) (S (QLn N))) with (lastValue N) in Fee.
 destruct (Z_lt_le_dec (lin3e9_unit.AP (upn N)) (lastValue N)) as [A|A];[|left;exact (conj LP A)].
 destruct (Z_lt_le_dec (lastValue N) (lin3e227_upper.tollL (upn N))) as [B|B];[right;left;exact (conj LP (conj A B))|right;right;exact (conj LP (conj B Fee))].
Qed.
(* the ending as a non-empty exit: the visit is S QL, where marker 0 was kept *)
Theorem lean_exit N : 9<=level N -> leanStop N -> lineExit N (S (QLn N)) FE (qeLift N+upn N+3) /\ (valueAt (d0 N) (r0 N) (QLn N) 0<=lin3e9_unit.AP (upn N))%Z.
Proof. intros K9 (LP & B). exact (conj (lin3xx2_exit.exit_lean N K9 LP B) (lin3xw5_facts.kept_at_last (level N) K9)). Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Section Checker.
Variables tab root : nat -> LineLevel -> bool.
Hypothesis Core : lin3ya7_rest.coreGives tab root.
Theorem lean_rest N r : goneG tab root N r=true -> leanStop N -> stepFrom N.
Proof.
 intros T (LP & Band). unfold lin3ya7_rest.goneG,lin3ya7_rest.liftSizeT in T. repeat rewrite lazy_and in T. destruct T as ((H & (Si & Zt)) & Tb).
 destruct (big N (lin3ya7_rest.head_five tab root N r H)) as (z & E). subst N. pose proof (lin3ya7_rest.head_facts tab root z _ H) as HF. pose proof HF as (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm).
 set (N:=S (S (S (S z)))) in *. assert (K7:7<=level N) by (clear - K9;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 pose proof (lin3w48_c_y01g_num.lifts_size_ok N (S z) _ (lQ r) (startZ r) Lq Es Si) as Sf.
 refine (Core z r (QLn N) (match lS r with MergeLift => S (QLn N) | _ => QLn N end) _ _ HF Tb _ _ (Nat.lt_le_incl _ _ Lt) (lin3ya0_z_w48_c_y01g_num.zero_ok (level N) (QLn N) (lQ r) K7 Lq Zt) (lin3xx2_exit.exit_lean N K9 LP Band) ltac:(discriminate) _).
 - destruct (lS r);first [exact (le_S _ _ Lt)|exact (le_S _ _ (le_S _ _ Lt))].
 - unfold endZ. destruct (lS r);first [exact (eq_trans Lq (eq_sym (Z.add_0_r _)))|exact (eq_trans (Nat2Z.inj_succ _) (f_equal Z.succ Lq))].
 - intros ws h RR G. refine (lin3ya7_rest.win_gone N (S z) _ _ EN Lt Sf _). pose proof (lin3ya7_rest.grow_back N _ h RR) as Gb. fold N in G,Gb |- *. revert G Gb. destruct (lS r);clear;intros;lia.
Qed.
(* the kept ending from the VALUE, not from a test *)
Theorem late_value N r : lin3ya7_rest.isLift r=true -> goneG tab root N r=true -> lin3xw5_cover.lateStop N -> stepFrom N.
Proof.
 intros Is T (LP & Va). unfold lin3ya7_rest.goneG,lin3ya7_rest.liftSizeT in T. repeat rewrite lazy_and in T. destruct T as ((H & (Si & _)) & Tb).
 destruct (big N (lin3ya7_rest.head_five tab root N r H)) as (z & E). subst N. pose proof (lin3ya7_rest.head_facts tab root z _ H) as HF. pose proof HF as (Z1 & K9 & K41 & Lf & V & HD & Big & Es & Lq & Lt & Ro & RT & Rm).
 set (N:=S (S (S (S z)))) in *. assert (K7:7<=level N) by (clear - K9;lia). assert (EN:level N=S z+7) by (unfold N,level;clear;lia).
 assert (Eq:Z.of_nat (S (QLn N))=(lQ r+1)%Z) by (clear - Lq;lia).
 refine (Core z r (S (QLn N)) (S (QLn N)) _ _ HF Tb (le_S _ _ (le_S _ _ Lt)) _ (le_S _ _ (Nat.lt_le_incl _ _ Lt)) Va (exit_late N K7 LP) ltac:(destruct (Nat.even (u4 N));discriminate) _).
 - rewrite Eq. unfold endZ. unfold lin3ya7_rest.isLift in Is. destruct (lS r);try discriminate Is. reflexivity.
 - intros ws h _ G. exact (win_late N (S z) _ ws EN (lin3w48_c_y01g_num.lifts_size_ok N (S z) _ (lQ r) (startZ r) Lq Es Si) G).
Qed.
Theorem late_any N r : lin3ya7_rest.isLift r=true -> goneG tab root N r=true -> latePass N -> (5*(266864896*lin3h92_meter.measuredL (level N) (QLn N))<=2^lin3e83_law.pK (level N))%Z -> stepFrom N.
Proof.
 intros Is T LP Lo. assert (Hd:headG root N r=true) by (unfold lin3ya7_rest.goneG in T;repeat rewrite lazy_and in T;tauto).
 destruct (lin3ya7_rest.head_ends tab root N r Hd) as (_ & K9 & _).
 destruct (late_split N K9 LP Lo) as [S|[S|S]];[exact (late_value N r Is T S)|exact (lean_rest N r T S)|exact (lin3ya7_rest.gone_rest tab root Core N r T S)].
Qed.
End Checker.
End WidthS.
