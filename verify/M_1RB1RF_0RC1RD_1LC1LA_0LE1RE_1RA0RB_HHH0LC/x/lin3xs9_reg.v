From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xs9_kid lin3ex4_kid lin3xg8_reg lin3x92_level lin3b2_rle lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e35_kap lin3e368_origin lin3e36_res lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e573_order lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e695_law lin3e696_law lin3e699_guard lin3e700_space lin3e728_guard lin3e729_caller lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3e787_stop lin3e787_visit lin3e83_law lin3e91_chain lin3e9_unit lin3ex4_head lin3f01_enter lin3f01_guard lin3f01_site lin3f01_sweep lin3f02_last lin3f02_site lin3f03_guard lin3f18_sweep lin3f27_fold lin3f27_link lin3i22_rear lin3k_phi lin3r_rules lin3v04_band lin3v05_end lin3v15_empty lin3v18_second lin3v19_floor lin3v19_hbot lin3v23_chain lin3v23_head lin3v23_low lin3v23_rows lin3v23_unpaid lin3w07_pair lin3w11_rows lin3w14_head lin3w14_stop lin3w23_marker lin3w24_tight lin3w32_cstop lin3w32_cthree lin3w36_dec lin3w37_chain lin3w37_stop lin3w41_head lin3w41_stop lin3w48_c_w12_level lin3w48_c_w14_dec lin3w48_c_w14_facts lin3w48_c_w17_rest lin3w48_c_w17_step lin3w48_c_w24_two lin3w48_c_w36_level lin3w48_c_w36_test lin3w48_c_w37_level lin3w48_c_w39_tight lin3w48_c_w41_level lin3w48_c_w44_tight lin3w48_fast lin3w56_head lin3x04_dec lin3x04_exits lin3x04_heads lin3x04_site lin3x04_step lin3x04_stop lin3x05_case lin3x05_child lin3x05_guard lin3x05_law lin3x05_merge lin3x05_site lin3x05_slot lin3x05_stopf lin3x32_frame lin3x52_root lin3y03_gap lin3y03_kid lin3y03_level lin3y03_num.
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
(* lin3xs9 (ROOTGAP): CHECKER BRANCH (thin) over lin3xs9_kid.first_step_any: child level over a First root, gapT not asked.  In the product form this branch disappears: it is StopAny x HeadAny x RowsAny.  Not a statement that the machine never halts. *)
Definition markT (k:nat) (r:RegLevel) : bool := match gS r with Lift => if liftT k (gQ r) then true else lin3x92_level.tollT k (gQ r) | _ => true end.
Definition rowG (r:RegLevel) : bool := match gW r with Paid|Odd3 => (row 0 r+4<=?callZ r)%Z | Tight => true | Low2 => (2<=?gC r mod 4)%Z | _ => false end.
Definition lowG (r:RegLevel) : bool := match gW r with Low2 => (row 0 r+4<=?callZ r)%Z | _ => true end.
Definition firstG (cm:bool) (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 Nat.eqb (k mod 4) 0 &&& lin3ex4_kid.isFirst (gR r) &&& lin3xs9_kid.stopF (gS r) &&& markT k r &&& (gC r+4<=?gQ r)%Z &&& rowG r &&& lowG r &&& cm &&& childT k (row 2 r) (above z r) z.
(* CHILD LEVEL, ROOT First, gapT NOT ASKED *)
Definition firstT (n0 z:nat) (r:RegLevel) : bool := firstG (commonT n0 z r) n0 z r.
Definition firstTq (n0 z:nat) (r:RegLevel) : bool := firstG (lin3xg8_reg.q_y03_level_commonT n0 z r) n0 z r.
Theorem firstT_by n0 z r : firstTq n0 z r=true -> firstT n0 z r=true.
Proof. unfold firstT,firstTq. rewrite lin3xg8_reg.q_y03_level_commonT_ok. exact (fun H=>H). Qed.
Theorem first_line n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> firstT n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx T. unfold firstT,firstG in T. cbv zeta in T.
 apply both in T. destruct T as (T & Ct). apply both in T. destruct T as (T & Cm). apply both in T. destruct T as (T & Lo). apply both in T. destruct T as (T & Rg).
 apply both in T. destruct T as (T & Cq). apply both in T. destruct T as (T & Mk). apply both in T. destruct T as (T & Sf). apply both in T. destruct T as (K4 & Fi).
 apply Nat.eqb_eq in K4. apply Z.leb_le in Cq. unfold markT in Mk. unfold rowG in Rg. unfold lowG in Lo.
 refine (lin3xs9_kid.first_step_any n0 z r src Start Nx K4 Fi Sf _ Cq _ _ _ Cm Ct).
 - intro E. rewrite E in Mk. destruct (liftT _ _);[left;reflexivity|right;exact Mk].
 - destruct (gW r);try discriminate Rg;try (right;apply Z.leb_le;first [exact Rg|exact Lo]). left. reflexivity.
 - intro E. rewrite E in Rg. apply Z.leb_le. exact Rg.
 - destruct (gW r);try discriminate Rg;exact I.
Qed.
