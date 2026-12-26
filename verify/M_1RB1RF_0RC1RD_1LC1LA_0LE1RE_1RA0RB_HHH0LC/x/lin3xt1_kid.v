From BusyCoq Require BB62 TM.
From L3 Require lin3e35_kap lin3e83_law lin3e437_six lin3e554_source lin3e653_start lin3e699_guard lin3e729_caller lin3e787_stop lin3f01_guard lin3f03_guard lin3f27_link lin3i22_rear lin3v05_end lin3w23_marker lin3w32_cthree lin3w43_face lin3w43_root lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w43_level lin3x04_exits lin3x04_stop lin3x05_child lin3x05_guard lin3x05_law lin3x05_stopf lin3x32_frame lin3xd8_reg lin3xh1_contact lin3xh1_reg lin3xh1_root lin3xj5_step lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e41_tow lin3e221_loop lin3e223_place lin3e35_kap lin3e83_law lin3e257_measured lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast lin3ex4_kid.
Local Open Scope nat_scope.
(* lin3xj5_kid: CHILD level (0 mod 4), stop One / Three / Four / Full, root OCCUPIED with contact charge in 120..240 (kind High, 15 A / X with X = 4^P) at a root date 1 mod 4, row two Paid:
   lin3w43_one.high_one (level 87's merge; it does not mention the route) wired into the child step.  n0 = level - 5, z = level - 7; the tests inside take the LEVEL VALUE.
   One level step; nothing here says that the machine never halts. *)
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
From L3 Require lin3xt1_two lin3xt1_head lin3xp7_gone lin3xo5_root lin3xh1_reg lin3x32_frame lin3w07_pair.
Local Open Scope nat_scope.
(* lin3xt1_kid (stage lin3xt1, part law + thinnest branch): CHILD level (0 mod 4), stop One / Three / Four / Full (MergeTwo), root OCCUPIED with a High contact
   (charge 15A/X in 120..240) at a root date 3 mod 4, row two Paid, with NO test on row two's marker 0 at the added date F+1 (saved or gone is total, lin3exv_dates.two_total).
   Parts: the occupied stop of lin3ex4_kid.stop_occ (occCase from lin3xo5_root.occ_root_high), the reading lin3xt1_two.child_second_total (saved: lin3w56_head.child_second_anyX; gone: child_second_goneS), the child step lin3xt1_head.child_step_genG3.
   n0 = level - 5, z = level - 7; the tests inside take the LEVEL VALUE.  One level step; nothing here says that the machine never halts. *)
Definition kidHG (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopO (gS r) &&& lin3xh1_reg.isHigh r &&& Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?3)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 ogapT k (gC r).
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Theorem hg_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidHG n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidHG in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A2,A3.
 destruct (reg_parts n0 z r A1) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A3;lia).
 unfold lin3xh1_reg.isHigh in A6. destruct (gR r) eqn:Er;try discriminate A6. unfold rowsP in Rw. destruct (gW r) eqn:Ew;try discriminate A6.
 unfold rootP in RP. cbv zeta in RP.
 pose proof (mod_date _ r 3 V A4) as M.
 destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (_ & St & S2 & _).
 pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
 pose proof (fun fr=>lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A0 fr Fl) as Dec.
 pose proof (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw A2) as SE.
 pose proof (ogap_ok k (gC r) K Pk V A) as Og.
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 destruct (lin3xo5_root.occ_root_high n z Kz M RP St (lin3w23_marker.last_marker k K Pk)) as (OC & X4 & _ & _ & _).
 assert (Odd:C mod 2=1) by (clear -M;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia).
 destruct (stop_occ n z (gS r) Kz A5 Pk H SP Odd OC Og) as (mode & Law & Stop).
 pose proof (lin3xt1_two.child_second_total n z _ _ _ _ _ _ Kz M ltac:(clear - Big;lia) EX EF Rw X4 SE) as Sec.
 destruct (lin3xt1_head.child_step_genG3 n0 z mode _ _ src Kz A5 Z1 Zc C0 Hh EP S2 OC Law Stop M C12 X4 Cq4 St Sec (Dec _) Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
End Kid.
From L3 Require lin3xm8_reg lin3xh0_reg lin3xs3_reg.
Lemma hg_route n0 z r : kidHG n0 z r=true -> level (S n0) mod 4=0.
Proof. intro H. unfold kidHG in H. cbv zeta in H. do 6 (apply both in H;destruct H as (H & _)). apply both in H. destruct H as (_ & H). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
(* over ANY sound old checker of the merged table type (the thinnest wiring; in the product form this is the root part "High at C = 3 mod 4, row two gone" on the child route) *)
Definition hgOver (old:nat->nat->lin3xh0_reg.anyLevel->bool) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => if kidHG n0 z r then true else old n0 z t | _ => old n0 z t end.
Theorem hg_over_level old : lin3xm8_reg.regSound old -> lin3xm8_reg.regSound (hgOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold hgOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (kidHG n0 z r) eqn:E;[destruct (M (hg_route n0 z r E))|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem hg_over_line old : lin3xm8_reg.kidSound old -> lin3xm8_reg.kidSound (hgOver old).
Proof.
 intros Old n0 z t src Start Nx H M. unfold hgOver in H. destruct t as [r|r|r];try exact (Old _ _ _ src Start Nx H M).
 destruct (kidHG n0 z r) eqn:E;[exact (hg_line n0 z r src Start Nx E)|exact (Old _ _ _ src Start Nx H M)].
Qed.
Theorem hg_over_keep old n0 z t : old n0 z t=true -> hgOver old n0 z t=true.
Proof. intro H. unfold hgOver. destruct t as [r|r|r];try exact H. destruct (kidHG n0 z r);[reflexivity|exact H]. Qed.
(* over the widest merged checker lin3xs3_reg.allR9 *)
Definition allR10 : nat->nat->lin3xh0_reg.anyLevel->bool := hgOver lin3xs3_reg.allR9.
Theorem all_lineR10 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allR10 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (hg_over_line _ lin3xs3_reg.all_lineR9 n0 z t src). Qed.
Theorem all_levelR10 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allR10 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (hg_over_level _ lin3xs3_reg.all_levelR9 n0 z t src). Qed.
Theorem keep_allR9 n0 z t : lin3xs3_reg.allR9 n0 z t=true -> allR10 n0 z t=true.
Proof. exact (hg_over_keep _ n0 z t). Qed.
