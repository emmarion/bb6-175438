From BusyCoq Require Individual62.
From L3 Require lin3e328_opening lin3e350_high lin3e351_via lin3e352_early lin3e352_join lin3e352_via lin3e353_join lin3e353_via lin3e354_via lin3e356_join lin3e356_join_run lin3e357_gate lin3e406_tail lin3e406_tail_run.
From Coq Require Import List Arith NArith ZArith Lia String.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e328_opening.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_live.DatedInv lin3e259_block.currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv lin3e327_plan.five_plan lin3e108_l1s.trlN lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres lin3e326_suffix.last_left.
Local Opaque lin3e334_record.emitted lin3e324_schedule.prefix5.
Local Opaque lin3e96_ind.nnL lin3e330_generate.start_gap lin3e330_generate.generated lin3e108_l1s.trlG lin3e94_trunc.TrS.
From L3 Require Import lin3e351_via lin3e352_early lin3e352_via.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
From L3 Require Import lin3e353_via lin3e352_join lin3e354_via lin3e353_join lin3e328_opening lin3e356_join lin3e357_gate lin3e350_high lin3e406_tail.
Local Open Scope nat_scope.
Theorem blank_tagged : tagged_sweep.
Proof.
 destruct lin3e356_join_run.blank_residue as (u & x & y & b & D & Sum).
 pose proof (plus_one _ _ Sum sweep_gate) as M.
 destruct (via40 bottom5 c0 u x y b D) as (Rt & src & H).
 destruct (via64 bottom5 c0 y b Rt src H) as (rs & a & g & R & dst & E & Cong).
 pose proof (mod40 _ _ Cong M) as A.
 destruct (via120 bottom5 c0 rs a g R dst E) as (b' & h & mid & E1 & Cong1).
 destruct (via128 bottom5 c0 rs a g b' h mid E1) as (r & y' & g' & R' & dst' & D1 & J).
 pose proof (sum_shift _ _ _ _ _ A Cong1 J) as B.
 destruct (via256 bottom5 c0 r y' g' R' dst' D1) as (R2 & a2 & dst2 & E2 & Cong2).
 destruct (via640 bottom5 c0 R2 r y' a2 dst2 E2) as (v & g2 & xs & b2 & dst3 & P & Len & Bound & Stack & Run & Cong3).
 exact (lin3e406_tail_run.tag640 R2 r v g2 xs b2 dst3 Run (conj P (conj Len (conj Bound Stack)))
   ltac:(clear - B Cong2 Cong3;lia)).
Qed.
