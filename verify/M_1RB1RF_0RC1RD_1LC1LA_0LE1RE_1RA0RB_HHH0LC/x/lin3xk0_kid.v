From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w11_rows lin3w14_head lin3w14_stop lin3w23_marker lin3w24_tight lin3w32_cstop lin3w32_cthree lin3w36_dec lin3w37_chain lin3w37_stop lin3w41_head lin3w41_stop lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w24_two lin3w48_c_w36_level lin3w48_c_w36_test lin3w48_c_w37_level lin3w48_c_w39_tight lin3w48_c_w41_level lin3w48_c_w44_tight lin3w48_fast lin3w56_head lin3x04_dec lin3x04_exits lin3x04_heads lin3x04_site lin3x04_step lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3x32_frame lin3x52_root lin3y03_gap lin3y03_kid lin3y03_level lin3y03_num.
From L3 Require lin3xk0_exit lin3v21_cthree lin3v21_four lin3v09_site lin3w26_lean lin3xj5_kid lin3xj5_step lin3xh0_reg lin3xh1_reg lin3xh1_contact lin3xh1_root lin3w43_face lin3x05_child lin3x05_site lin3x05_guard lin3f02_last lin3x04_site lin3x04_stop lin3w14_stop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e223_place lin3e35_kap lin3e699_guard lin3y03_num lin3y03_gap lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation pK := lin3e83_law.pK.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation F1 := lin3f27_link.F1.
Local Notation FE := lin3f27_link.FE.
Local Notation childT := lin3w48_c_w14_facts.childT.
Local Notation childOutR := lin3v23_chain.childOutR.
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
From L3 Require Import lin3ex4_kid.
(* lin3xk0_kid (written by work/lin3xk0/gen_kid.py): CHILD level (0 mod 4) with the stop ThreeLean (CrossThree, 15/4 < R <= 60/13): the stop laws from lin3xk0_exit.three_exit_lean, for free, first and occupied roots,
   and the checker branches kidXL / kidYL / kidOL / kidHL = lin3ex4_kid.kidX / kidY / kidO and lin3xj5_kid.kidH with this stop in place of theirs.  n0 = level - 5, z = level - 7; the tests inside take the LEVEL VALUE.
   One level step; nothing here says that the machine never halts. *)
Theorem site_law_room n mode : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=mode -> lin3v09_site.roomGuard n q mode -> lin3x04_site.siteLaw n mode.
Proof.
 intros k q K Four Cs Guard U c Site. rewrite <-Cs in *. fold k q.
 destruct (lin3f02_site.four_single n Four) as (E & One).
 destruct (lin3v21_four.site_tail_room n U c K Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Theorem occ_law_room n mode : let k:=level n in let q:=lastTurn k in 7<=k -> k mod 4=0 -> lin3e787_stop.chooseStop k q=mode -> lin3v09_site.roomGuard n q mode -> lin3x05_child.siteLawO n mode.
Proof.
 intros k q K Four Cs Guard U c Site. rewrite <-Cs in *. fold k q.
 destruct (lin3f02_site.four_single n Four) as (E & One). destruct Site as (_ & Test & Site).
 destruct (lin3v09_site.selected_tail_room n q _ _ c (lin3e700_space.room_to_cross n K) (lin3f01_site.last_room n K) Test Guard Site) as (mid & Run & h & a & t & g & R & Data & Pay & End).
 destruct (lin3f01_sweep.data_index _ _ _ _ _ _ _ _ _ Data) as (Ea & Hh).
 destruct (lin3f01_site.turn_facts n q (lin3e700_space.room_to_cross n K)) as (_ & _ & _ & I0 & _).
 pose proof (lin3f01_site.last_room n K) as Room. fold k q in Room,I0,Ea,Hh.
 assert (X:lin3e368_origin.firstIndex false h=lin3e36_res.i0K k+a).
 { rewrite Ea. unfold lin3f01_enter.trailIndex,lin3e368_origin.pairBase,lin3e368_origin.firstIndex,lin3e368_origin.origin in *. lia. }
 destruct (lin3f02_last.tail_child n (lin3e91_chain.Fb1R (S n)) h a t g R mid E One X ltac:(lia) End) as (dst & P & F).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run P)|].
 exists h,a,t,g,R. exact (conj Data (conj Pay F)).
Qed.
Definition isLean (s:stopKind) : bool := match s with ThreeLean => true | _ => false end.
Lemma lean_parts n z s : let k:=level n in let q:=lastTurn k in k=z+7 -> k mod 4=0 -> isLean s=true -> stopP k s ->
 lin3e787_stop.chooseStop k q=lin3e787_stop.CrossThree /\ lin3v09_site.roomGuard n q lin3e787_stop.CrossThree /\ hhOf s q=20+4*q /\ cbOf s (PK k)=3*PK k+8 /\
 4<=lin3e705_end.turnsLeft (S n) (20+4*q) /\ lin3x04_exits.trailExit n lin3e787_stop.CrossThree (20+4*q) (3*PK k+8).
Proof.
 intros k q Ek K4 So SP. assert (K:7<=k) by (clear -Ek;lia). destruct s;try discriminate So. cbn [stopP] in SP. cbv zeta in SP. destruct SP as (Cs & E1 & E2). fold q in Cs,E1,E2.
 pose proof (lin3w26_lean.lean_three n K Cs E1 E2) as Lb.
 pose proof (lin3x04_stop.turns_any n z (20+4*q) Ek ltac:(clear;fold k q;lia)) as U20. cbv zeta in U20.
 split;[exact Cs|]. split;[exact (proj1 Lb)|]. split;[reflexivity|]. split;[reflexivity|]. split;[exact U20|]. exact (lin3xk0_exit.three_exit_lean n K K4 Cs Lb U20).
Qed.
Theorem lean_mode n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> isLean s=true -> stopP k s ->
 lin3x04_site.siteLaw n lin3e787_stop.CrossThree /\ (rootCase k (rootDate k) -> seedGap k -> lin3v19_hbot.childStopH n lin3e787_stop.CrossThree (hhOf s q) (cbOf s (PK k))) /\
 (rootFirst k (rootDate k) -> lin3w14_stop.childStopT n lin3e787_stop.CrossThree (hhOf s q) (cbOf s (PK k))).
Proof.
 intros k q Ek K4 Pk So SP. assert (K:7<=k) by (clear -Ek;lia). pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct (lean_parts n z s Ek K4 So SP) as (Cs & Gd & Eh & Ec & U & Ex). fold k q in Cs,Gd,Eh,Ec,U,Ex. rewrite Ec in Cb. rewrite Eh,Ec.
 split;[exact (site_law_room n _ K K4 Cs Gd)|]. split.
 - intros RC Sg. exact (lin3x04_stop.stop_of_exit n _ _ _ K Cb Lm RC Sg Ex U).
 - intro Fi. exact (lin3w14_stop.stopT_of_exit n _ _ _ K Cb Lm Fi Ex U).
Qed.
Theorem lean_X n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> isLean s=true -> stopP k s -> rootCase k (rootDate k) -> seedGap k ->
 exists TD:tailRel,lin3w37_stop.siteLawX n TD /\ lin3w37_stop.childStopX n TD (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP RC Sg. destruct (lean_mode n z s Ek K4 Pk So SP) as (Law & Stop & _).
 exists (fun U=>lin3f01_site.tailData n q (lin3e787_visit.lastRear k U) lin3e787_stop.CrossThree).
 split;[exact Law|exact (lin3w37_stop.stop_of_mode n lin3e787_stop.CrossThree _ _ (Stop RC Sg))].
Qed.
Theorem lean_occ n z s : let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=0 -> (64<=pK k)%Z -> isLean s=true -> stopP k s -> rootDate k mod 2=1 -> (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z -> lin3x05_child.occGap k ->
 exists mode,lin3x05_child.siteLawO n mode /\ lin3x05_child.childStopO n mode (hhOf s q) (cbOf s (PK k)).
Proof.
 intros k q Ek K4 Pk So SP Odd Ca Og. assert (K:7<=k) by (clear -Ek;lia). pose proof (lin3w23_marker.last_marker k K Pk) as Lm. pose proof (proj2 (proj1 (size_ok k s K))) as Cb.
 destruct (lean_parts n z s Ek K4 So SP) as (Cs & Gd & Eh & Ec & U & Ex). fold k q in Cs,Gd,Eh,Ec,U,Ex. rewrite Ec in Cb. rewrite Eh,Ec.
 exists lin3e787_stop.CrossThree. split;[exact (occ_law_room n _ K K4 Cs Gd)|exact (lin3x05_child.stop_of_exitO n _ _ _ K Cb Lm Odd Ca Og Ex U)].
Qed.
Definition kidXL (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 isLean (gS r) &&& rootX (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 (if isFirst (gR r) then gapT k (gC r) else true) &&& match gS r with Lift => liftT k (gQ r) | _ => true end.
Definition kidYL (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 isLean (gS r) &&& rowY (gC r mod 4) (gW r) &&& isFirst (gR r) &&& Nat.eqb (k mod 4) 0 &&&
 (match gW r with Tight => 0 | _ => row 0 r+4 end<=?match gW r with Tight => 0 | _ => callZ r end)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 match (gC r mod 4)%Z with 2%Z | 3%Z => gapT k (gC r) | _ => true end.
Definition kidOL (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 isLean (gS r) &&& rootO (gC r mod 4) (gR r) (gW r) &&& Nat.eqb (k mod 4) 0 &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&&
 ogapT k (gC r) &&& (if (gC r mod 4=?3)%Z then cutE (direct k (scaleT k) 0) (row 0 r) (callZ r+2)%Z (scaleT k) else true).
Definition kidHL (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 isLean (gS r) &&& lin3xh1_reg.isHigh r &&& Nat.eqb (k mod 4) 0 &&& (gC r mod 4=?1)%Z &&& (gC r+4<=?gQ r)%Z &&& (row 0 r+4<=?callZ r)%Z &&& commonT n0 z r &&& childT k (row 2 r) (above z r) z &&& ogapT k (gC r).
Section Kid.
Variables (n0 z:nat) (r:RegLevel) (src:Q*tape).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation q := (lastTurn k).
Local Notation P := (upperP k).
Lemma mod_of a : Z.of_nat C=gC r -> (gC r mod 4=Z.of_nat a)%Z -> C mod 4=a.
Proof. intros V H. rewrite <-V in H. change 4%Z with (Z.of_nat 4) in H. rewrite <-Nat2Z.inj_mod in H. exact (Nat2Z.inj _ _ H). Qed.
Lemma mod_all : Z.of_nat C=gC r -> (C mod 4=0 /\ (gC r mod 4=0)%Z) \/ (C mod 4=1 /\ (gC r mod 4=1)%Z) \/ (C mod 4=2 /\ (gC r mod 4=2)%Z) \/ (C mod 4=3 /\ (gC r mod 4=3)%Z).
Proof.
 intro V. pose proof (mod_of 0 V) as M0. pose proof (mod_of 1 V) as M1. pose proof (mod_of 2 V) as M2. pose proof (mod_of 3 V) as M3. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in M0,M1,M2,M3.
 pose proof (Z.mod_pos_bound (gC r) 4 ltac:(clear;lia)) as B.
 assert (E:(gC r mod 4=0 \/ gC r mod 4=1 \/ gC r mod 4=2 \/ gC r mod 4=3)%Z) by (clear -B;lia).
 destruct E as [E|[E|[E|E]]];auto 10.
Qed.
Ltac fin X := let d:=fresh "dst" in let R:=fresh "R" in let O:=fresh "O" in let H:=fresh "Hd" in destruct X as (d & R & O & H);exists d;split;[exact R|];unfold lin3x32_frame.lineEntry;do 5 eexists;split;[exact O|exact H].
Theorem xl_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidXL n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidXL in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A4;lia).
 assert (RC:rootCase k C).
 { unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate A6;[left|left|right;left|right;right];first [exact RP|exact (proj2 RP)]. }
 assert (Sg:seedGap k).
 { destruct (isFirst (gR r)) eqn:If;[exact (gap_ok k (gC r) K Pk V A0)|]. intro Fi. exfalso.
   unfold rootP in RP. cbv zeta in RP. destruct (gR r);try discriminate A6;try discriminate If;[exact (proj1 RP Fi)|exact (proj1 (lin3v15_empty.empty_not_first k C K RP) Fi)]. }
 destruct (lean_X n z (gS r) Kz A5 Pk H SP RC Sg) as (TD & Law & Stop).
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 set (hh:=hhOf (gS r) q) in *. set (cb:=cbOf (gS r) (PK k)) in *. clearbody hh cb.
 destruct (paidRow (gW r)) eqn:Pw.
 - destruct (rows_std n0 z r Kz K Zc EX EF A1 Fl Pw Rw A3) as (S2 & St & SE & Wm & EP & Rows).
   destruct (Rows lin3v23_rows.lowaS lin3v23_head.lowbZ hh cb (proj2 Hh)) as (fo & ws & yhi & RZ).
   destruct (Rows lin3v23_rows.lowaS lin3v23_rows.lowbS hh cb (proj2 Hh)) as (fo' & ws' & yhi' & RS). clear Rows.
   assert (C32:32<=cb) by (clear -C0;lia).
   unfold rootP in RP. cbv zeta in RP. unfold rootX in A6. rewrite Pw in A6. destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A6;destruct (gR r);try discriminate A6.
   all: first
   [ fin (lin3ex4_head.child_step_genZX n0 z TD hh cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop RP C12 Cq3 (or_introl M) St SE RZ Start Nx)
   | fin (lin3ex4_head.child_step_genZX n0 z TD hh cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop RP C12 Cq3 (or_intror (conj M Wm)) St SE RZ Start Nx)
   | fin (lin3w37_chain.child_step_genX n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_twoH n cb K RP C12 M) St SE RS Start Nx)
   | fin (lin3w37_chain.child_step_genX n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_threeH n cb K C32 RP C12 M Cq3) St SE RS Start Nx)
   | fin (lin3ex4_head.child_step_genSX n0 z TD hh cb (P+4) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3x04_heads.child_root_empty n K RP C12 M) ltac:(clear;lia) Cq4 Wm St SE RZ Start Nx)
   | fin (lin3ex4_head.child_step_genSX n0 z TD hh cb (2*P+7) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3x04_heads.child_root_extra n K (proj1 RP) (proj2 RP) C12 M) ltac:(clear;lia) Cq4 Wm St SE RZ Start Nx)
   | fin (lin3ex4_head.child_step_genS2X n0 z TD hh cb (3*P+7) fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3x52_root.child_root_empty2 n K RP C12 M) ltac:(clear;lia) Cq4 St SE RZ Start Nx)
   | fin (lin3w41_head.child_step_genF n0 z TD hh _ cb fo' ws' yhi' src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3w41_head.child_root_full3 n K (proj1 RP) (proj2 RP) C12 M Cq4) St SE RS Start Nx) ].
 - assert (Lw:gW r=Low2 /\ isFirst (gR r)=true /\ (2<=gC r mod 4)%Z).
   { unfold rootX in A6. rewrite Pw in A6. destruct (gR r);try discriminate A6;destruct (gW r);try discriminate A6;(split;[reflexivity|split;[reflexivity|apply Z.leb_le;exact A6]]). }
   destruct Lw as (Lw & If & C2).
   assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate If;exact RP).
   destruct (rows_low n0 z r Kz K Zc EX EF A1 Fl Lw Rw) as (S2 & Ld & EP & Rows).
   destruct (Rows lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU hh cb (proj2 Hh)) as (fo & ws & yhi & RU). clear Rows.
   assert (C32:32<=cb) by (clear -C0;lia).
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];[exfalso;clear -Mz C2;lia|exfalso;clear -Mz C2;lia| |].
   + fin (lin3ex4_head.child_step_genUX n0 z TD hh _ cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_twoH n cb K Fi C12 M) Ld RU Start Nx).
   + fin (lin3ex4_head.child_step_genUX n0 z TD hh _ cb fo ws yhi src Kz A5 Z1 C0 Hh EP S2 RC Law Stop (lin3v19_hbot.child_root_threeH n cb K C32 Fi C12 M Cq3) Ld RU Start Nx).
Qed.
Theorem yl_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidYL n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidYL in H. cbv zeta in H.
 do 7 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A3. apply Z.leb_le in A2.
 destruct (reg_parts n0 z r A1) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Fi:rootFirst k C) by (unfold rootP in RP;cbv zeta in RP;destruct (gR r);try discriminate A4;exact RP).
 assert (RC:rootCase k C) by (left;exact Fi).
 destruct (lean_mode n z (gS r) Kz A3 Pk H SP) as (Law & StopH & StopT). specialize (StopT Fi).
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 set (hh:=hhOf (gS r) q) in *. set (cb:=cbOf (gS r) (PK k)) in *. clearbody hh cb. assert (C32:32<=cb) by (clear -C0;lia).
 unfold rowsP in Rw. unfold rowY in A5.
 destruct (gW r) eqn:Ew;try (destruct (gC r mod 4)%Z as [|[p|p|]|];discriminate A5).
 - destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (V2 & St & S2 & _).
   assert (Dn:(row 0 r+4<=callZ r)%Z) by exact A2.
   assert (Cu:lin3w48_c_w12_level.cutT k 0 (row 0 r) (callZ r+1)%Z (scaleT k)=true) by exact (proj1 (lin3w48_c_w12_level.parts k z _ _ _ _ _ _ K Kz Rw)).
   destruct (cut_second n _ _ _ K EX EF Cu) as (Wm & Tl & Zr & E2 & Lo).
   pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
   pose proof (fun fr=>lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A0 fr Fl) as Dec.
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A5;try discriminate A5.
   + assert (SP2:lin3w24_tight.secondEndsP n).
     { unfold lin3w24_tight.secondEndsP. cbv zeta. fold k. split;[clear -EF E2 Dn;lia|]. unfold lin3w24_tight.endsPaid. cbv zeta.
       split;[pose proof (Nat.div_le_lower_bound (horizonX k) 2 2 ltac:(clear;lia) ltac:(clear -E2 Lo;lia)) as D;exact D|]. split;[exact Tl|exact Zr]. }
     fin (lin3w48_c_w39_tight.child_step_genT0 n0 z lin3e787_stop.CrossThree hh cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law StopT Fi C12 Cq3 M St SP2 (Dec _) Start Nx).
   + fin (lin3w14_head.child_step_genT n0 z lin3e787_stop.CrossThree hh cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law StopT Fi C12 Cq3 M Wm St (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw Dn) (Dec _) Start Nx).
 - destruct Rw as (Pt & T & _). destruct (lin3w48_c_w24_two.paid_facts k _ _ _ K EX EF Pt) as (E2 & St & S2 & SP2).
   pose proof (lin3w48_c_w17_rest.level_entry k z _ _ _ _ _ K Kz EX E2 T) as EP.
   pose proof (fun fr=>lin3w48_c_w17_step.child_dec_rest n z _ _ _ _ _ Kz K EX E2 T A0 fr Fl) as Dec.
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A5,A;try discriminate A5.
   + fin (lin3w48_c_w39_tight.child_step_genT0 n0 z lin3e787_stop.CrossThree hh cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law StopT Fi C12 Cq3 M St SP2 (Dec _) Start Nx).
   + fin (lin3w24_tight.child_step_gen4T n0 z lin3e787_stop.CrossThree hh _ cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law (StopH RC (gap_ok k (gC r) K Pk V A)) (lin3v19_hbot.child_root_twoH n cb K Fi C12 M) St SP2 (Dec _) Start Nx).
   + fin (lin3w24_tight.child_step_gen4T n0 z lin3e787_stop.CrossThree hh _ cb src Kz A3 Z1 Zc C0 Hh EP S2 RC Law (StopH RC (gap_ok k (gC r) K Pk V A)) (lin3v19_hbot.child_root_threeH n cb K C32 Fi C12 M Cq3) St SP2 (Dec _) Start Nx).
Qed.
Theorem ol_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidOL n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidOL in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A3,A4.
 destruct (reg_parts n0 z r A2) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A4;lia).
 unfold rowsP in Rw. destruct (gW r) eqn:Ew;try (destruct (gR r);discriminate A6).
 destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (V2 & St & S2 & _).
 pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
 pose proof (fun fr=>lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A1 fr Fl) as Dec.
 pose proof (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw A3) as SE.
 pose proof (ogap_ok k (gC r) K Pk V A0) as Og.
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 assert (Occ:C mod 2=1 /\ lin3x05_site.occCase k /\ (lin3x05_guard.contact k<=4*4^Z.of_nat P)%Z /\ (C mod 4=1 \/ C mod 4=3 /\ (gC r mod 4=3)%Z)).
 { unfold rootP in RP. cbv zeta in RP.
   destruct (mod_all V) as [(M & Mz)|[(M & Mz)|[(M & Mz)|(M & Mz)]]];rewrite Mz in A6;destruct (gR r);try discriminate A6;
   (split;[clear -M;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia|]).
   - destruct (lin3x05_case.case_one k K M RP) as (O & Cc). auto.
   - destruct (lin3x05_case.case_three_low k K M RP St) as (O & Cc). auto.
   - destruct (lin3x05_case.case_three_middle k K M RP St) as (O & Cc). auto. }
 destruct Occ as (Odd & OC & Cc & Md).
 destruct (lean_occ n z (gS r) Kz A5 Pk H SP Odd (lin3x05_guard.case_cap k K OC) Og) as (mode & Law & Stop).
 set (hh:=hhOf (gS r) q) in *. set (cb:=cbOf (gS r) (PK k)) in *. clearbody hh cb.
 destruct Md as [M|(M & Mz)].
 - fin (lin3x05_child.child_step_genO n0 z mode hh cb src Kz A5 Z1 Zc C0 Hh EP S2 OC Law Stop M C12 Cc Cq4 St SE (Dec _) Start Nx).
 - rewrite Mz in A. change (3=?3)%Z with true in A. cbv iota in A. rewrite cut_e in A.
   fin (lin3w56_head.child_step_genO3 n0 z mode hh cb src Kz A5 Z1 Zc C0 Hh EP S2 OC Law Stop M C12 Cc Cq4 St (ends_X n _ _ _ K C12 M EX EF V2 SE A) (Dec _) Start Nx).
Qed.
(* root occupied, contact 120..240 (High), C = 1 mod 4: lin3xj5_kid.h_line with the lean stop *)
Section High.
Import lin3e41_tow lin3e257_measured.
Theorem hl_line : c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src -> kidHL n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry n z dst.
Proof.
 intros Start Nx H. unfold kidHL in H. cbv zeta in H.
 do 8 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in A5. apply Z.leb_le in A2,A3.
 destruct (reg_parts n0 z r A1) as ((Kz & Z1 & Zb0) & (V & VQ & Cq3 & Big) & Pk & SP & RP & EX & EF & Rw & Fl).
 assert (K:7<=k) by (clear - Kz;lia). assert (Zc:(Z.of_nat z<=1000000)%Z) by (clear - Zb0;lia). assert (C12:12<=C) by (clear - Big;lia).
 assert (Cq4:C+4<=q) by (clear - V VQ A3;lia).
 unfold lin3xh1_reg.isHigh in A6. destruct (gR r) eqn:Er;try discriminate A6. unfold rowsP in Rw. destruct (gW r) eqn:Ew;try discriminate A6.
 unfold rootP in RP. cbv zeta in RP. pose proof (lin3xj5_kid.high_four k RP) as Cc.
 pose proof (mod_date _ r 1 V A4) as M.
 assert (Bw:lin3xh1_contact.highW k).
 { destruct RP as [Lo Hi]. split;[exact Lo|]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (dP (lowD k 3))) ltac:(clear;lia) ltac:(clear;lia)) as Pw. cbv zeta. clear - Hi Pw. lia. }
 destruct (lin3xh1_root.facts_w k K M Bw) as (Pr & XA & _).
 destruct (lin3w48_c_w12_level.row2 k z _ _ _ _ _ _ K Kz EX EF Rw) as (_ & St & S2 & _).
 pose proof (lin3w48_c_w12_level.level_entry k z _ _ _ _ _ _ K Kz EX EF Rw) as EP.
 pose proof (lin3w48_c_w14_dec.ends_of n z _ _ _ _ _ _ Kz K EX EF Rw A2) as SE.
 pose proof (ogap_ok k (gC r) K Pk V A) as Og.
 destruct (size_ok k (gS r) K) as (C0 & Hh).
 destruct (lean_occ n z (gS r) Kz A5 Pk H SP (proj1 Pr) XA Og) as (mode & Law & Stop).
 destruct (lin3xj5_step.child_step_genH n0 z mode _ _ src Kz A5 Z1 Zc C0 Hh EP S2 (lin3w43_face.enter_high n K M Pr) Law Stop M C12 Cc Cq4 St SE
  (lin3w48_c_w14_dec.child_dec n z _ _ _ _ _ _ Kz K EX EF Rw A0 _ Fl) Start Nx) as (d & R & O & Hd).
 exists d. split;[exact R|]. unfold lin3x32_frame.lineEntry. do 5 eexists. split;[exact O|exact Hd].
Qed.
End High.
End Kid.
(* the four branches for the stop ThreeLean *)
Definition kidL (n0 z:nat) (r:RegLevel) : bool := if isLean (gS r) then (if kidXL n0 z r then true else if kidYL n0 z r then true else if kidOL n0 z r then true else kidHL n0 z r) else false.
Theorem lean_line n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> kidL n0 z r=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H. unfold kidL in H. destruct (isLean (gS r));[|discriminate H].
 destruct (kidXL n0 z r) eqn:E1;[exact (xl_line n0 z r src Start Nx E1)|]. destruct (kidYL n0 z r) eqn:E2;[exact (yl_line n0 z r src Start Nx E2)|].
 destruct (kidOL n0 z r) eqn:E3;[exact (ol_line n0 z r src Start Nx E3)|exact (hl_line n0 z r src Start Nx H)].
Qed.
(* ONE checker: on the child kidL (new), lin3xj5_kid.kidH (level 216) and lin3xh0_reg.allR2; on pinch and fold allR2.  The table type is lin3xh0_reg.anyLevel. *)
Definition allC (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0 then match t with lin3xh0_reg.Reg r => if kidL n0 z r then true else if lin3xj5_kid.kidH n0 z r then true else lin3xh0_reg.allR2 n0 z t | _ => lin3xh0_reg.allR2 n0 z t end
 else lin3xh0_reg.allR2 n0 z t.
Theorem allC_level n0 z t (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allC n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ nextAt (S n0) (S z) false (Wk (S (S n0)) (S z)) dst.
Proof. intros Start Nx H M. unfold allC in H. rewrite (proj2 (Nat.eqb_neq _ _) M) in H. exact (lin3xh0_reg.all_levelR2 n0 z t src Start Nx H M). Qed.
Theorem allC_line n0 z t (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> allC n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allC in H. rewrite (proj2 (Nat.eqb_eq _ _) M) in H. destruct t as [r|r|r];try exact (lin3xh0_reg.all_lineR2 n0 z _ src Start Nx H M).
 destruct (kidL n0 z r) eqn:E;[exact (lean_line n0 z r src Start Nx E)|]. destruct (lin3xj5_kid.kidH n0 z r) eqn:E2;[exact (lin3xj5_kid.h_line n0 z r src Start Nx E2)|].
 exact (lin3xh0_reg.all_lineR2 n0 z _ src Start Nx H M).
Qed.
Theorem allC_keep n0 z t : lin3xh0_reg.allR2 n0 z t=true -> allC n0 z t=true.
Proof. intro H. unfold allC. rewrite H. destruct (Nat.eqb (level (S n0) mod 4) 0);[|reflexivity]. destruct t as [r|r|r];try reflexivity. destruct (kidL n0 z r);[reflexivity|]. destruct (lin3xj5_kid.kidH n0 z r);reflexivity. Qed.
Theorem allC_keepK n0 z r : lin3xj5_kid.allK n0 z r=true -> allC n0 z (lin3xh0_reg.Reg r)=true.
Proof.
 intro H. unfold lin3xj5_kid.allK in H. unfold allC. destruct (Nat.eqb (level (S n0) mod 4) 0) eqn:E;[|exact (lin3xh0_reg.keep_allH n0 z r H)].
 destruct (kidL n0 z r);[reflexivity|]. destruct (lin3xj5_kid.kidH n0 z r);[reflexivity|exact (lin3xh0_reg.keep_allR n0 z r H)].
Qed.
Theorem allC_lean n0 z r : level (S n0) mod 4=0 -> kidL n0 z r=true -> allC n0 z (lin3xh0_reg.Reg r)=true.
Proof. intros M H. unfold allC. rewrite (proj2 (Nat.eqb_eq _ _) M),H. reflexivity. Qed.
