(* lin3ya0_z_xe4_kid: lin3xe4_kid, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3ex4_kid lin3ya0_z_ex4_kid lin3xe4_site lin3xe4_stop lin3xs6_z_xe4_stop lin3xe4_law lin3xe4_four lin3xs6_z_xe4_four lin3xe4_child lin3xs6_z_xe4_child lin3xe4_head lin3xs6_z_xe4_head lin3xe4_miss lin3ya0_z_xe4_miss lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3xs6_z_ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3xs6_z_v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3xs6_z_v19_hbot lin3v23_chain lin3xs6_z_v23_chain lin3v23_head lin3xs6_z_v23_head lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_unpaid lin3xs6_z_v23_unpaid lin3w07_pair lin3xs6_z_w07_pair lin3w11_rows lin3w14_head lin3xs6_z_w14_head lin3w14_stop lin3xs6_z_w14_stop lin3w23_marker lin3w24_tight lin3xs6_z_w24_tight lin3w32_cstop lin3xs6_z_w32_cstop lin3w32_cthree lin3xs6_z_w32_cthree lin3w36_dec lin3xs6_z_w36_dec lin3w37_chain lin3xs6_z_w37_chain lin3w37_stop lin3xs6_z_w37_stop lin3w41_head lin3xs6_z_w41_head lin3w41_stop lin3xs6_z_w41_stop lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_dec lin3ya0_z_w48_c_w14_dec lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w17_rest lin3ya0_z_w48_c_w17_rest lin3w48_c_w17_step lin3ya0_z_w48_c_w17_step lin3w48_c_w24_two lin3ya0_z_w48_c_w24_two lin3w48_c_w36_level lin3ya0_z_w48_c_w36_level lin3w48_c_w36_test lin3ya0_z_w48_c_w36_test lin3w48_c_w37_level lin3ya0_z_w48_c_w37_level lin3w48_c_w39_tight lin3ya0_z_w48_c_w39_tight lin3w48_c_w41_level lin3ya0_z_w48_c_w41_level lin3w48_c_w44_tight lin3ya0_z_w48_c_w44_tight lin3w48_fast lin3ya0_z_w48_fast lin3w56_head lin3xs6_z_w56_head lin3x04_dec lin3xs6_z_x04_dec lin3x04_exits lin3xs6_z_x04_exits lin3x04_heads lin3xs6_z_x04_heads lin3x04_site lin3x04_step lin3xs6_z_x04_step lin3x04_stop lin3xs6_z_x04_stop lin3x05_case lin3x05_child lin3xs6_z_x05_child lin3x05_guard lin3xs6_z_x05_guard lin3x05_law lin3x05_merge lin3xs6_z_x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3xs6_z_x05_stopf lin3x32_frame lin3xs6_z_x32_frame lin3x52_root lin3xs6_z_x52_root lin3y03_gap lin3ya0_z_y03_gap lin3y03_kid lin3ya0_z_y03_kid lin3y03_level lin3ya0_z_y03_level lin3y03_num lin3ya0_z_y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3ya0_z_y03_level lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xe4_kid.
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
Definition commonM (n0 z:nat) (r:RegLevel) : bool :=
 let k:=level (S n0) in sizeT k z r &&& stopT k (gS r) (gQ r) &&& lin3ya0_z_xe4_miss.missT k (gC r) &&& rowsT k z r.
Definition kidM (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 stopN (gS r) &&& isPaid (gW r) &&& (gC r mod 4=?3)%Z &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonM n0 z r &&& childT k (row 2 r) (above z r) z &&& ogapT k (gC r).
Lemma miss_parts n0 z r : let k:=level (S n0) in commonM n0 z r=true -> gW r=Paid ->
 (k=z+7 /\ 1<=z /\ (Z.of_nat z+16<=Z.of_nat z+16)%Z) /\ (Z.of_nat (rootDate k)=gC r /\ Z.of_nat (lastTurn k)=gQ r /\ 2*(8*k+64)<=rootDate k) /\ (64<=pK k)%Z /\ stopP k (gS r) /\
 (rootDate k mod 2=1 /\ lin3xe4_stop.early k /\ lin3xe4_miss.missBand k) /\
 pK k=scaleT k /\ Z.of_nat (finalK k)=callZ r /\ lin3ya0_z_w48_c_w12_level.levelT k z (scaleT k) (callZ r) (row 0 r) (row 1 r) (row 2 r) (above z r)=true /\ lin3w48_c_w12_level.fronts (row 2 r) (above z r) z=F1.
Proof.
 intros k H Ew. unfold commonM in H. cbv zeta in H. fold k in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (Sz & St).
 unfold sizeT in Sz. do 7 (apply both in Sz;let A:=fresh "A" in destruct Sz as (Sz & A)). clear A A0. apply Nat.eqb_eq in Sz. apply Nat.leb_le in A5. apply Z.leb_le in A1,A2,A3,A4.
 assert (K:7<=k) by (clear - Sz;lia).
 destruct (stop_ok k (gS r) (gQ r) K St) as (VQ & SP). destruct (lin3ya0_z_xe4_miss.miss_ok k (gC r) K Ro) as (V & P & Odd & Ea & Ba).
 split;[exact (conj Sz (conj A5 A4))|]. split;[split;[exact V|split;[exact VQ|clear - V A3;lia]]|]. split;[exact P|]. split;[exact SP|]. split;[exact (conj Odd (conj Ea Ba))|].
 split;[exact (scale_ok k)|]. split;[exact (final_ok k (gC r) ltac:(clear - A3;lia) V)|].
 unfold rowsT in Rw. cbv zeta in Rw. apply both in Rw. destruct Rw as (Fr & Rw). split;[|exact (front_ok _ _ _ Fr)].
 rewrite Ew in Rw. rewrite <-level_eq. exact Rw.
Qed.
Theorem stop_miss n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> stopN s=true -> stopP k s -> rootDate k mod 2=1 -> lin3xe4_stop.early k -> lin3x05_child.occGap k ->
 exists mode,lin3xe4_law.siteLawM n mode /\ lin3xs6_z_xe4_stop.childStopM n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd Ea Og. assert (K:7<=k) by (clear -Ek;lia).
 pose proof (lin3w23_marker.last_marker k K Pk) as Lm.
 pose proof (lin3x04_stop.turns_any n z (18+4*q) Ek ltac:(clear;fold k q;lia)) as U18. pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20.
 pose proof (proj2 (proj1 (lin3ex4_kid.size_ok k s K))) as Cb.
 destruct s;try discriminate So;cbn [stopP] in SP;cbv zeta in SP;cbn [lin3y03_kid.hhOf lin3y03_kid.cbOf] in *;destruct SP as (Cs & Ta).
 - exists lin3e787_stop.CrossOne. split;[exact (lin3xe4_law.miss_law_guard n _ K K4 Cs (lin3ex4_kid.guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3xs6_z_xe4_stop.stop_of_exitM n _ _ _ K Cb Lm Odd Ea Og (lin3xs6_z_x04_exits.one_exit n K K4 Cs Ta U18) U18).
 - exists lin3e787_stop.CrossThree. split;[exact (lin3xe4_law.miss_law_guard n _ K K4 Cs (lin3ex4_kid.guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3xs6_z_xe4_stop.stop_of_exitM n _ _ _ K Cb Lm Odd Ea Og (lin3xs6_z_w32_cthree.three_exit n K K4 Cs Ta U20) U20).
 - exists lin3e787_stop.CrossFour. split;[exact (lin3xe4_law.miss_law_guard n _ K K4 Cs (lin3ex4_kid.guard_of n _ K Cs Ta (lin3f03_guard.arith_four k q _ Ta)))|].
   exact (lin3xs6_z_xe4_four.miss_stop_four n K K4 Cs Ta Lm Odd Ea Og).
Qed.
Ltac fin X := let d:=fresh "dst" in let R:=fresh "R" in let O:=fresh "O" in let H:=fresh "Hd" in destruct X as (d & R & O & H);exists d;split;[exact R|];unfold lin3xs6_z_x32_frame.lineEntry;do 5 eexists;split;[exact O|exact H].
Theorem m_line (n0 z:nat) (r:RegLevel) (BU:list lin3b2_rle.run->list lin3b2_rle.run) (rb:nat) (src:Q*tape) :
 let n:=S n0 in let k:=level n in
 (7<=k -> rootDate k mod 4=3 -> lin3xe4_miss.missBand k -> lin3xs6_z_xe4_child.rootLaw BU n) ->
 (7<=k -> rootDate k mod 4=3 -> lin3xe4_miss.missBand k -> lin3xs6_z_xe4_head.bottomLaw BU k rb) -> rb<=6*upperP k+18 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidM n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3xs6_z_x32_frame.lineEntry n z dst.
Proof.
 intros n k RL BL Rb Start Nx H. unfold kidM in H. cbv zeta in H. fold n k in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A4. apply Z.leb_le in A2,A3. apply Z.eqb_eq in A5.
 assert (Ew:gW r=Paid) by (destruct (gW r);try discriminate A6;reflexivity).
 destruct (miss_parts n0 z r A1 Ew) as ((Kz & Z1 & Zb0) & (V & VQ & Big) & Pk & SP & (Odd & Ea & Ba) & EX & EF & Rw & Fl). fold n k in Kz,V,VQ,Big,Pk,SP,Odd,Ea,Ba,EX,EF,Rw.
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=Z.of_nat z)%Z) by (clear - Zb0;lia). assert (C12:12<=rootDate k) by (clear - Big;lia).
 assert (Cq4:rootDate k+4<=lastTurn k) by (clear - V VQ A3;lia).
 assert (M:rootDate k mod 4=3).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mod,V. exact A5. }
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (V2 & St & S2 & _).
 pose proof (lin3ya0_z_w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
 pose proof (fun fr=>lin3ya0_z_w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A0 fr Fl) as Dec.
 pose proof (lin3ya0_z_w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw A2) as SE.
 pose proof (ogap_ok k (gC r) K Pk V A) as Og.
 destruct (lin3ex4_kid.size_ok k (gS r) K) as (C0 & Hh).
 destruct (stop_miss n z (gS r) Kz A4 Pk H SP Odd Ea Og) as (mode & Law & Stop).
 fin (lin3xs6_z_xe4_head.child_step_genM BU n0 z mode _ _ rb src Kz A4 Z1 Zc C0 Hh EP S2 Odd (RL K M Ba) Rb (BL K M Ba) Law Stop C12 Cq4 St SE (Dec _) Start Nx).
Qed.
End WidthS.
