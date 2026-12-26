(* lin3ya0_z_xf5_kid: lin3xf5_kid, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xe9_kid lin3ya0_z_xe9_kid lin3w13_rootg lin3xf5_mark lin3xf5_child lin3xs6_z_xf5_child lin3e9_unit lin3e573_order lin3e318_ratio lin3e671_law lin3e227_upper lin3xe9_reg lin3ya0_z_xe9_reg lin3xe9_child lin3xe9_pass lin3xs6_z_xe9_pass lin3x92_level lin3ya0_z_x92_level lin3x92_cap lin3x01_last lin3xs6_z_x01_last lin3ex4_head lin3xs6_z_ex4_head lin3x04_heads lin3xs6_z_x04_heads lin3x04_dec lin3xs6_z_x04_dec lin3x52_root lin3xs6_z_x52_root lin3w41_head lin3xs6_z_w41_head lin3w37_chain lin3xs6_z_w37_chain lin3w37_stop lin3xs6_z_w37_stop lin3v23_unpaid lin3xs6_z_v23_unpaid lin3v23_rows lin3xs6_z_v23_rows lin3v23_head lin3xs6_z_v23_head lin3v19_hbot lin3xs6_z_v19_hbot lin3v15_empty lin3xs6_z_v15_empty lin3v18_second lin3x04_step lin3xs6_z_x04_step lin3e27_geo lin3i20_start lin3e699_pin lin3e41_tow lin3ex4_wide lin3ya0_z_ex4_wide lin3b2_rle lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e437_six lin3e504_hist lin3e554_source lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e83_law lin3ex4_all lin3ya0_z_ex4_all lin3ex4_kid lin3ya0_z_ex4_kid lin3ex4_ohead lin3xs6_z_ex4_ohead lin3ex4_ostep lin3xs6_z_ex4_ostep lin3ex4_ostop lin3xs6_z_ex4_ostop lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3w22_mid lin3w41_band lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w37_level lin3ya0_z_w48_c_w37_level lin3w48_c_w41_level lin3ya0_z_w48_c_w41_level lin3w48_fast lin3ya0_z_w48_fast lin3x05_case lin3x05_guard lin3xs6_z_x05_guard lin3x05_site lin3x32_frame lin3xs6_z_x32_frame lin3y03_gap lin3ya0_z_y03_gap lin3y03_kid lin3ya0_z_y03_kid lin3y03_level lin3ya0_z_y03_level lin3y03_num lin3ya0_z_y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3ex4_kid lin3ya0_z_ex4_kid.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xf5_kid.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3xs6_z_v23_chain.childOutR.
Local Notation handOKR := lin3v23_low.handOKR.
Local Notation resOf := lin3v19_floor.resOf.
Local Notation upperP := lin3e223_place.upperP.
Local Notation secondD := lin3e437_six.secondD.
Local Notation initialUpper := lin3e554_source.initialUpper.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation botMg := lin3f27_link.botMg.
Local Notation botFront := lin3f27_link.botFront.
Local Notation rootFirst := lin3e695_law.rootFirst.
Local Notation rootCase := lin3e696_law.rootCase.
Local Notation seedGap := lin3f18_sweep.seedGap.
Local Notation tailRel := (list lin3b2_rle.run->nat->nat->nat->N->list lin3b2_rle.run->Prop).
Local Notation vK k := (lin3e729_caller.returnFields (secondD k) (initialUpper k) (horizonX k)).
Local Notation lastMark k u := (wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) u).
Local Notation hhOf := lin3y03_kid.hhOf.
Local Notation cbOf := lin3y03_kid.cbOf.
Local Notation entryPrices k z := (lin3e785_join.entryPrices k z lin3e756_wide.Inner).
Local Opaque lin3e223_place.upperP lin3e671_law.rootDate lastTurn PK.
Definition apT (k:nat) (Q:Z) : bool := geT k Q apC apA.
Definition overT (k:nat) (Q:Z) : bool := if lin3ya0_z_x92_level.tollT k Q then true else apT k Q.
Definition kidG (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 lin3xe9_reg.liftK (gS r) &&& rootX (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 (if isFirst (gR r) then gapT k (gC r) else true) &&& overT k (gQ r).
Definition kidGO (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 lin3xe9_reg.liftK (gS r) &&& lin3ex4_wide.rootW (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 ogapT k (gC r) &&& overT k (gQ r) &&&
 (if (gC r mod 4=?3)%Z then cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k) else true).
Lemma over_ok k Q : 7<=k -> (64<=pK k)%Z -> (1<=Q)%Z -> Z.of_nat (lastTurn k)=Q -> overT k Q=true ->
 (lin3e9_unit.AP (upperP k)<lin3e573_order.valueAt (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k)) 0)%Z.
Proof.
 intros K P Q1 V H. unfold overT in H. destruct (lin3ya0_z_x92_level.tollT k Q) eqn:T.
 - pose proof (lin3x92_cap.toll_zero k K P (lin3ya0_z_xe9_kid.toll_ok k Q K Q1 V T)) as Le.
   pose proof (lin3e318_ratio.toll_ratio _ (lin3w13_rootg.reg_row k K)) as TR. cbv zeta in TR. destruct TR as (_ & _ & Rr & _).
   clear - Le Rr. lia.
 - unfold apT in H. apply (ge_ok k Q K Q1) in H;[|vm_compute;discriminate|vm_compute;discriminate].
   rewrite <-V,Nat2Z.id in H. exact (lin3xf5_mark.ap_zero k K P H).
Qed.
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Local Notation mod_all := (lin3ya0_z_ex4_kid.mod_all n0 r).
Ltac fin X := let d:=fresh "dst" in let R:=fresh "R" in let O:=fresh "O" in let H:=fresh "Hd" in destruct X as (d & R & O & H);exists d;split;[exact R|];unfold lin3xs6_z_x32_frame.lineEntry;do 5 eexists;split;[exact O|exact H].
Theorem kid_gone : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidG n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidG in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=Z.of_nat z)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A4;lia).
 assert (RC:rootCase k C).
 { unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate A6;[left|left|right;left|right;right];first [exact RP|exact (proj2 RP)]. }
 assert (Sg:seedGap k).
 { destruct (isFirst (gR r)) eqn:If;[exact (gap_ok k (gC r) K Pk V A0)|]. intro Fi. exfalso.
   unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate A6;try discriminate If;[exact (proj1 RP Fi)|exact (proj1 (lin3v15_empty.empty_not_first k C K RP) Fi)]. }
 assert (Es:gS r=Lift) by (unfold lin3xe9_reg.liftK in H;destruct (gS r);try discriminate H;reflexivity).
 rewrite Es in SP. unfold stopP in SP. cbv zeta in SP. destruct (lin3w48_c_w41_level.lift_sides n z Kz) as (Rm & U4).
 pose proof (over_ok k (gQ r) K Pk ltac:(clear - VQ Cq4;lia) VQ A) as Tt. assert (Cl:C<q) by (clear - Cq4;lia).
 pose proof (lin3xs6_z_xf5_child.gone_child_stop n z Kz A5 Pk SP Tt Rm U4 Cl Big RC Sg) as Stop.
 pose proof (lin3xf5_child.gone_child_site n z Kz A5 SP Rm Cl) as Law.
 set (TD:=lin3w37_stop.wideTail n) in *.
 destruct (size_ok k Lift K) as (C0 & Hh).
 cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in C0,Hh.
 set (hh:=18+4*q) in *. set (cb:=PK k+4) in *. clearbody hh cb.
 destruct (paidRow (gW r)) eqn:Pw.
 - destruct (rows_std n0 z r Kz K Zc EX EF A1 Fl Pw Rw A3) as (S2 & St & SE & Wm & EP & Rows).
   destruct (Rows lin3v23_rows.lowaS lin3v23_head.lowbZ hh cb (proj2 Hh)) as (fo & ws & yhi & RZ).
   destruct (Rows lin3v23_rows.lowaS lin3v23_rows.lowbS hh cb (proj2 Hh)) as (fo' & ws' & yhi' & RS). clear Rows.
   assert (C32:32<=cb) by (clear -C0;lia).
   unfold rootP in RP. cbv zeta in RP. unfold rootX in A6. rewrite Pw in A6. destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A6;destruct (gR r);try discriminate A6.
   all: first
   [ fin (lin3xs6_z_ex4_head.child_step_genZX n0 z TD hh cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop RP C12 Cq3 (or_introl M) St SE RZ Start Nx)
   | fin (lin3xs6_z_ex4_head.child_step_genZX n0 z TD hh cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop RP C12 Cq3 (or_intror (conj M Wm)) St SE RZ Start Nx)
   | fin (lin3xs6_z_w37_chain.child_step_genX n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_v19_hbot.child_root_twoH n cb K RP C12 M) St SE RS Start Nx)
   | fin (lin3xs6_z_w37_chain.child_step_genX n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_v19_hbot.child_root_threeH n cb K C32 RP C12 M Cq3) St SE RS Start Nx)
   | fin (lin3xs6_z_ex4_head.child_step_genSX n0 z TD hh cb (P+4) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_x04_heads.child_root_empty n K RP C12 M) ltac:(clear;lia) Cq4 Wm St SE RZ Start Nx)
   | fin (lin3xs6_z_ex4_head.child_step_genSX n0 z TD hh cb (2*P+7) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_x04_heads.child_root_extra n K (proj1 RP) (proj2 RP) C12 M) ltac:(clear;lia) Cq4 Wm St SE RZ Start Nx)
   | fin (lin3xs6_z_ex4_head.child_step_genS2X n0 z TD hh cb (3*P+7) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_x52_root.child_root_empty2 n K RP C12 M) ltac:(clear;lia) Cq4 St SE RZ Start Nx)
   | fin (lin3xs6_z_w41_head.child_step_genF n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_w41_head.child_root_full3 n K (proj1 RP) (proj2 RP) C12 M Cq4) St SE RS Start Nx) ].
 - assert (Lw:gW r=Low2 /\ isFirst (gR r)=true /\ (2<=gC r mod 4)%Z).
   { unfold rootX in A6. rewrite Pw in A6. destruct (gR r);try discriminate A6;destruct (gW r);try discriminate A6;(split;[reflexivity|split;[reflexivity|apply Z.leb_le;exact A6]]). }
   destruct Lw as (Lw & If & C2).
   assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate If;exact RP).
   destruct (rows_low n0 z r Kz K Zc EX EF A1 Fl Lw Rw) as (S2 & Ld & EP & Rows).
   destruct (Rows lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU hh cb (proj2 Hh)) as (fo & ws & yhi & RU). clear Rows.
   assert (C32:32<=cb) by (clear -C0;lia).
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];[exfalso;clear -Mz C2;lia|exfalso;clear -Mz C2;lia| |].
   + fin (lin3xs6_z_ex4_head.child_step_genUX n0 z TD hh _ cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_v19_hbot.child_root_twoH n cb K Fi C12 M) Ld RU Start Nx).
   + fin (lin3xs6_z_ex4_head.child_step_genUX n0 z TD hh _ cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3xs6_z_v19_hbot.child_root_threeH n cb K C32 Fi C12 M Cq3) Ld RU Start Nx).
Qed.
Theorem kid_gone_occ : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidGO n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidGO in H. cbv zeta in H.
 do 9 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A6. apply Z.leb_le in A4,A5.
 destruct (reg_parts n0 z r A3) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=Z.of_nat z)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A5;lia).
 assert (Pw:paidRow (gW r)=true) by (unfold lin3ex4_wide.rootW in A7;apply Bool.andb_true_iff in A7;exact (proj1 A7)).
 destruct (rows_std n0 z r Kz K Zc EX EF A2 Fl Pw Rw A4) as (S2 & St & SE & _ & EP & Rows).
 pose proof (ogap_ok k (gC r) K Pk V A1) as Og.
 assert (Es:gS r=Lift) by (unfold lin3xe9_reg.liftK in H;destruct (gS r);try discriminate H;reflexivity).
 rewrite Es in SP. unfold stopP in SP. cbv zeta in SP. pose proof SP as Lf.
 pose proof (over_ok k (gQ r) K Pk ltac:(clear - VQ Cq4;lia) VQ A0) as Tt. assert (Cl:C<q) by (clear - Cq4;lia).
 destruct (lin3w48_c_w41_level.lift_sides n z Kz) as (Rm & U4).
 destruct (size_ok k Wide K) as (C0 & Hh). cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in C0,Hh.
 destruct (Rows lin3v23_rows.lowaS lin3v23_head.lowbZ (18+4*q) (PK k+4) (proj2 Hh)) as (fo & ws & yhi & RZ). clear Rows.
 unfold rootP in RP. cbv zeta in RP. unfold lin3ex4_wide.rootW in A7. rewrite Pw in A7.
 assert (Md:(C mod 4=1 /\ lin3x05_case.lowBand k) \/ (C mod 4=3 /\ (gC r mod 4=3)%Z /\ (lin3x05_case.lowBand k \/ lin3w22_mid.midBand k))).
 { destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A7;destruct (gR r);try discriminate A7;auto 6. }
 destruct Md as [(M & LB)|(M & Mz & B)].
 - destruct (lin3x05_case.case_one k K M LB) as (OC & Cc).
   pose proof (lin3xs6_z_xf5_child.gone_occ_stop n z Kz A6 Pk Lf Tt Rm U4 Cl Big OC Og) as Stop.
   fin (lin3xs6_z_ex4_ostep.child_step_sizedOX _ _ n0 z _ (18+4*q) (3*P+9) (PK k+4) _ _ fo ws yhi src Kz A6 Z1 (proj2 C0) (le_n _) Hh EP S2 OC (lin3xf5_child.gone_occ_site n z Kz A6 Lf Rm Cl)
    (lin3xs6_z_ex4_ohead.head_occX n z _ (18+4*q) (PK k+4) Kz C0 Stop M C12 Cc Cq4 St SE) RZ Start Nx).
 - assert (X:lin3x05_site.occCase k /\ (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z).
   { destruct B as [B|B];[exact (lin3x05_case.case_three_low k K M B St)|exact (lin3x05_case.case_three_middle k K M B St)]. }
   destruct X as (OC & Cc). rewrite Mz in A. change (3=?3)%Z with true in A. cbv iota in A. rewrite cut_e in A.
   assert (V2:Z.of_nat (lin3e653_start.horizonX k)=row 0 r).
   { unfold rowsP in Rw. destruct (gW r);try discriminate Pw;[exact (proj1 (lin3ya0_z_w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw))|exact (proj1 (lin3ya0_z_w48_c_w37_level.second_only n _ _ _ K EX EF (proj1 Rw) A4))]. }
   pose proof (lin3xs6_z_xf5_child.gone_occ_stop n z Kz A6 Pk Lf Tt Rm U4 Cl Big OC Og) as Stop.
   fin (lin3xs6_z_ex4_ostep.child_step_sizedOX6 _ _ n0 z _ (18+4*q) (6*P+18) (PK k+4) _ _ fo ws yhi src Kz A6 Z1 (proj2 C0) (le_n _) Hh EP S2 OC (lin3xf5_child.gone_occ_site n z Kz A6 Lf Rm Cl)
    (lin3xs6_z_ex4_ohead.head_occ3X n z _ (18+4*q) (PK k+4) Kz C0 Stop M C12 Cc Cq4 St (ends_X n _ _ _ K C12 M EX EF V2 SE A)) RZ Start Nx).
Qed.
End Kid.
Definition goneAll (n0 z:nat) (r:RegLevel) : bool := if Nat.eqb (level (S n0) mod 4) 0 then (if kidG n0 z r then true else kidGO n0 z r) else lin3ya0_z_xe9_reg.zeroR n0 z r.
Theorem goneAll_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> goneAll n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3ya0_z_xe9_kid.exitOf n0 z dst.
Proof.
 intros Start Nx H. unfold goneAll in H. unfold lin3ya0_z_xe9_kid.exitOf. destruct (Nat.eqb (level (S n0) mod 4) 0).
 - destruct (kidG n0 z r) eqn:E;[exact (kid_gone n0 z r src Start Nx E)|exact (kid_gone_occ n0 z r src Start Nx H)].
 - exact (lin3ya0_z_xe9_reg.zero_level n0 z r src Start Nx H).
Qed.
End WidthS.
