From BusyCoq Require Individual62.
From L3 Require lin3e328_opening lin3e354_opening lin3e356_blank lin3e356_blank_run lin3e356_via.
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
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Opaque lin3e236_deposit.depositSize lin3e98_frz0.Nfz.
From L3 Require Import lin3e354_opening lin3e328_opening lin3e356_blank lin3e356_via.
Local Open Scope nat_scope.
Theorem blank_residue : exists u x y b,
 At24 bottom5 c0 u x y b /\
 ((Z.of_nat y+Z.of_nat b) mod 4=(blank_width+1) mod 4)%Z.
Proof.
 destruct (opening_residue bottom5 c0 blank_width lin3e356_blank_run.blank_sum)
   as (u & x & y & b & A & B).
 exists u,x,y,b. exact (conj B A).
Qed.
